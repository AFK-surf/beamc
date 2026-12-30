/-
  Front A-23: Concrete Zero-Callback Bridge for `opt.unbox.unbox_ints` on `CoreToFullSsa.program`

  Part 1 (`UnboxIntsConcrete.lean`):
  - Purely static `IntBoxReuseDom f`, `IntFactsInductive f facts fi`, and `UnboxIntsProgramWf p fi facts external`
    (zero runtime callbacks, zero `Reachable`/`World`/`Runtime` assumptions).
  - Structural invariants for all loops of `opt.unbox.unbox_ints`:
    - `unbox_ints_loop0` (`classify_int_value` -> `kinds`)
    - `unbox_ints_loop1` + `loop2` (`live` bitset: `Known live v -> kinds[v] != .No` + `Closed`)
    - `unbox_ints_loop4` (`Shadows` -> `shadow` table, `val_types` growth, injectivity on non-Box)
    - `unbox_ints_loop5` (`IntBlockMap` -> per-block param boxing + 1->1 / 1->2 instruction mapping)
    - `unbox_ints_loop6` + `loop7` (`masks` exact characterization)
    - `unbox_ints_loop8` (terminator remapping via `IntRewrite.terminators`).
-/
import BeamcProofs.Opt.Extracted.UnboxScalarRefinement
import BeamcProofs.Opt.Extracted.UnboxScalarClosure
import BeamcProofs.Opt.Extracted.UnboxScalarShadows
import BeamcProofs.Opt.Extracted.UnboxScalarParams
import BeamcProofs.Opt.Extracted.UnboxFloatsConcrete

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok)
open Specret (Functions Values)
open BeamcProofs.Opt.Extracted.Unbox (allInstrOperands allTermOperands block_params_len_lt)
open FullPassSound.Dce (IncomingEdges IncomingOrigin incomingAt production_incoming_edges
  referenceArms lists_reference_arm listed_reference_arm noSwitch
  production_definitions production_definition_origin production_destinations)
open FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open BeamcCore.Opt.InterfProofs (bmem contains_eq new_spec insert_spec clear_spec)

/-! ### 1. Purely static well-formedness & inductive range-soundness for `unbox_ints` -/

/-- `v` is defined in `f` by an integer boxing instruction `.BoxI64 v raw`. -/
def IsIntBoxDef (f : ssa.SsaFunction) (v raw : ssa.ValId) : Prop :=
  ∃ (bv pv : Nat) (blkv : ssa.SsaBlock),
    f.blocks.val[bv]? = some blkv ∧
    blkv.instrs.val[pv]? = some (.BoxI64 v raw)

/-- Purely static SSA dominance/availability certificate for `Kind.Box raw` (`ShadowSource.reuse`)
in `f`. Mirrors `Unbox.BoxReuseDom` for `.BoxI64 v raw`, including the `reach` guard so it can be
constructed directly from `ssa.verify.verify_code f = ok 0#u8` via `IntBoxReuseDom.ofVerifyCode`. -/
structure IntBoxReuseDom (f : ssa.SsaFunction) : Type where
  reach : Nat → Nat → Prop
  avail : Nat → Nat → ssa.ValId → Prop
  reach_entry : reach 0 0
  reach_step_instr : ∀ b pos blk ins,
    f.blocks.val[b]? = some blk → blk.instrs.val[pos]? = some ins →
    reach b pos → reach b (pos + 1)
  reach_step_jump : ∀ b blk dst dstBlk args,
    f.blocks.val[b]? = some blk → Bsm.TermJumpEdge blk.term dst args →
    f.blocks.val[dst.val]? = some dstBlk →
    reach b blk.instrs.val.length → reach dst.val 0
  reach_step_fail : ∀ b pos blk ins fb fbBlk,
    f.blocks.val[b]? = some blk → blk.instrs.val[pos]? = some ins →
    Bsm.InstrFailBlock ins fb → f.blocks.val[fb.val]? = some fbBlk →
    reach b pos → reach fb.val 0
  entry_init : ∀ v raw, IsIntBoxDef f v raw → ¬ avail 0 0 v
  step_instr : ∀ b pos blk ins v raw,
    f.blocks.val[b]? = some blk →
    blk.instrs.val[pos]? = some ins →
    reach b pos →
    IsIntBoxDef f v raw →
    avail b (pos + 1) v →
    (avail b pos v ∧ raw ∉ verifierDestinations ins) ∨ ins = .BoxI64 v raw
  step_nonbox_kill : ∀ b pos blk ins v raw,
    f.blocks.val[b]? = some blk →
    blk.instrs.val[pos]? = some ins →
    reach b pos →
    IsIntBoxDef f v raw →
    ins ≠ .BoxI64 v raw →
    avail b (pos + 1) v →
    avail b pos v ∧ raw ∉ verifierDestinations ins
  step_jump : ∀ (b : Nat) (blk : ssa.SsaBlock) (target : ssa.BlockId) (tblk : ssa.SsaBlock)
      (args : Values) (v raw : ssa.ValId),
    f.blocks.val[b]? = some blk →
    (blk.term = .Jump target args ∨
      (∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2 ∧
        ((target = t1 ∧ args = a1) ∨ (target = t2 ∧ args = a2)))) →
    f.blocks.val[target.val]? = some tblk →
    reach b blk.instrs.val.length →
    IsIntBoxDef f v raw →
    avail target.val 0 v →
    avail b blk.instrs.val.length v
  box_raw_not_param_at_avail : ∀ (b : Nat) (tblk : ssa.SsaBlock) (v raw : ssa.ValId),
    f.blocks.val[b]? = some tblk →
    reach b 0 →
    IsIntBoxDef f v raw →
    avail b 0 v →
    raw ∉ tblk.params.val
  box_not_self : ∀ v raw, IsIntBoxDef f v raw → v ≠ raw
  arith_arg_avail : ∀ (b pos : Nat) (blk : ssa.SsaBlock) (op : U8) (d l r raw : ssa.ValId),
    f.blocks.val[b]? = some blk →
    blk.instrs.val[pos]? = some (arithmeticRow op d l r) →
    reach b pos →
    ((IsIntBoxDef f l raw → avail b pos l) ∧ (IsIntBoxDef f r raw → avail b pos r))
  term_arg_avail : ∀ (b : Nat) (blk : ssa.SsaBlock) (target : ssa.BlockId) (args : Values)
      (k : Nat) (arg raw : ssa.ValId),
    f.blocks.val[b]? = some blk →
    (blk.term = .Jump target args ∨
      (∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2 ∧
        ((target = t1 ∧ args = a1) ∨ (target = t2 ∧ args = a2)))) →
    reach b blk.instrs.val.length →
    args.val[k]? = some arg →
    IsIntBoxDef f arg raw →
    avail b blk.instrs.val.length arg
  step_fail : ∀ (b pos : Nat) (blk : ssa.SsaBlock) (ins : ssa.SsaInstr) (fb : ssa.BlockId)
      (fbBlk : ssa.SsaBlock) (v raw : ssa.ValId),
    f.blocks.val[b]? = some blk →
    blk.instrs.val[pos]? = some ins →
    Bsm.InstrFailBlock ins fb →
    f.blocks.val[fb.val]? = some fbBlk →
    reach b pos →
    IsIntBoxDef f v raw →
    avail fb.val 0 v →
    avail b pos v

/-- Zero-overhead constructor when `f` has no pre-existing `.BoxI64` instructions. -/
def IntBoxReuseDom.ofNoBoxI64 {f : ssa.SsaFunction}
    (hno : ∀ b ∈ f.blocks.val, ∀ ins ∈ b.instrs.val, ∀ dst raw, ins ≠ .BoxI64 dst raw) :
    IntBoxReuseDom f where
  reach _ _ := True
  avail _ _ _ := False
  reach_entry := trivial
  reach_step_instr _ _ _ _ _ _ _ := trivial
  reach_step_jump _ _ _ _ _ _ _ _ _ := trivial
  reach_step_fail _ _ _ _ _ _ _ _ _ _ _ := trivial
  entry_init _ _ h := by
    rcases h with ⟨bv, pv, blkv, hblk, hins⟩
    exact absurd rfl (hno blkv (List.mem_of_getElem? hblk) _ (List.mem_of_getElem? hins) _ _)
  step_instr _ _ _ _ _ _ _ _ _ h _ := by
    rcases h with ⟨bv, pv, blkv, hblk, hins⟩
    exact absurd rfl (hno blkv (List.mem_of_getElem? hblk) _ (List.mem_of_getElem? hins) _ _)
  step_nonbox_kill _ _ _ _ _ _ _ _ _ h _ _ := by
    rcases h with ⟨bv, pv, blkv, hblk, hins⟩
    exact absurd rfl (hno blkv (List.mem_of_getElem? hblk) _ (List.mem_of_getElem? hins) _ _)
  step_jump _ _ _ _ _ _ _ _ _ _ _ h _ := by
    rcases h with ⟨bv, pv, blkv, hblk, hins⟩
    exact absurd rfl (hno blkv (List.mem_of_getElem? hblk) _ (List.mem_of_getElem? hins) _ _)
  box_raw_not_param_at_avail _ _ _ _ _ _ h _ := by
    rcases h with ⟨bv, pv, blkv, hblk, hins⟩
    exact absurd rfl (hno blkv (List.mem_of_getElem? hblk) _ (List.mem_of_getElem? hins) _ _)
  box_not_self _ _ h := by
    rcases h with ⟨bv, pv, blkv, hblk, hins⟩
    exact absurd rfl (hno blkv (List.mem_of_getElem? hblk) _ (List.mem_of_getElem? hins) _ _)
  arith_arg_avail _ _ _ _ _ _ _ _ _ _ _ :=
    ⟨fun h => by
      rcases h with ⟨bv, pv, blkv, hblk, hins⟩
      exact absurd rfl (hno blkv (List.mem_of_getElem? hblk) _ (List.mem_of_getElem? hins) _ _),
     fun h => by
      rcases h with ⟨bv, pv, blkv, hblk, hins⟩
      exact absurd rfl (hno blkv (List.mem_of_getElem? hblk) _ (List.mem_of_getElem? hins) _ _)⟩
  term_arg_avail _ _ _ _ _ _ _ _ _ _ _ h := by
    rcases h with ⟨bv, pv, blkv, hblk, hins⟩
    exact absurd rfl (hno blkv (List.mem_of_getElem? hblk) _ (List.mem_of_getElem? hins) _ _)
  step_fail _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := False.elim h

/-- Purely static inductive range-soundness of `facts` for function `fi` in `unbox_ints`:
every `Kind.Const`, `Kind.Box`, `Kind.Arith`, and `Kind.Param` definition in executable blocks
respects any `int_range` recorded in `facts`.
- `boxRange` supports BOTH wide `Int64` bounds AND `.BoxI64 dst raw` forwarding `raw`'s interval
  (matching `opt.facts.transfer` and `opt.facts.well_formed`'s `[-2^59, 2^59-1]` fixnum constraint).
- `paramRange` integrates `exec` unreachable-edge pruning and `opt.facts.refine_arm`/`edge_arg_fact`
  branch-condition narrowing, enabling zero-callback construction from `opt.facts.check`.
Requires ZERO runtime callbacks (`Reachable`/`World`/`Runtime`). -/
structure IntFactsInductive (f : ssa.SsaFunction) (facts : opt.facts.Facts) (fi : Usize) : Type where
  exec : Nat → Prop
  defs : alloc.vec.Vec opt.cfg.DefSite
  vals : alloc.vec.Vec witness.ValFact
  defsEq : opt.cfg.def_sites f = ok defs
  valsEq : facts.vals.val[fi.val]? = some vals
  execEntry : f.blocks.val.length > 0 → exec 0
  execFail : ∀ (b pos : Nat) (blk : ssa.SsaBlock) (ins : ssa.SsaInstr) (fb : ssa.BlockId),
    f.blocks.val[b]? = some blk → exec b →
    blk.instrs.val[pos]? = some ins → Bsm.InstrFailBlock ins fb →
    exec fb.val
  constRange : ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk → exec b →
    ∀ dst n, .ConstSmall dst n ∈ blk.instrs.val →
    ∀ vf lo hi, opt.facts.Facts.val facts fi dst = ok vf →
      opt.facts.int_range vf = ok (some (lo, hi)) →
      lo.val ≤ n.val ∧ n.val ≤ hi.val
  boxRange : ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk → exec b →
    ∀ dst raw, .BoxI64 dst raw ∈ blk.instrs.val →
    ∀ vf lo hi, opt.facts.Facts.val facts fi dst = ok vf →
      opt.facts.int_range vf = ok (some (lo, hi)) →
      (lo.val ≤ Int64.minValue.toInt ∧ Int64.maxValue.toInt ≤ hi.val) ∨
      (∃ vfR loR hiR,
        opt.facts.Facts.val facts fi raw = ok vfR ∧
        opt.facts.int_range vfR = ok (some (loR, hiR)) ∧
        lo.val ≤ loR.val ∧ hiR.val ≤ hi.val)
  arithRange : ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk → exec b →
    ∀ op dst l r, arithmeticRow op dst l r ∈ blk.instrs.val →
    ∀ (af : ArithmeticFacts facts fi op l r) vf lo hi,
      opt.facts.Facts.val facts fi dst = ok vf →
      opt.facts.int_range vf = ok (some (lo, hi)) →
      lo.val ≤ af.resultRange.1.val ∧ af.resultRange.2.val ≤ hi.val
  paramRange : ∀ (b : Nat) (blk : ssa.SsaBlock) (arm : U32) (target : ssa.BlockId) (args : Values)
      (tblk : ssa.SsaBlock),
    f.blocks.val[b]? = some blk → exec b →
    ((blk.term = .Jump target args ∧ arm = opt.ir.ARM_JUMP) ∨
      (∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2 ∧
        ((target = t1 ∧ args = a1 ∧ arm = opt.ir.ARM_THEN) ∨
         (target = t2 ∧ args = a2 ∧ arm = opt.ir.ARM_ELSE)))) →
    f.blocks.val[target.val]? = some tblk →
    ∃ rf, opt.facts.refine_arm f defs.deref vals.deref blk.term arm = ok rf ∧
      (rf.feasible = true →
        exec target.val ∧
        ∀ (k : Nat) (p arg : ssa.ValId),
          tblk.params.val[k]? = some p →
          args.val[k]? = some arg →
          ∀ vfP loP hiP, opt.facts.Facts.val facts fi p = ok vfP →
            opt.facts.int_range vfP = ok (some (loP, hiP)) →
            ∃ vfA loA hiA,
              opt.facts.edge_arg_fact rf vals.deref arg = ok vfA ∧
              opt.facts.int_range vfA = ok (some (loA, hiA)) ∧
              loP.val ≤ loA.val ∧ hiA.val ≤ hiP.val)
  i64EntryNoRange : ∀ eb p, f.blocks.val[0]? = some eb → p ∈ eb.params.val →
    ∀ vf lo hi, opt.facts.Facts.val facts fi p = ok vf →
      opt.facts.int_range vf = ok (some (lo, hi)) → False
  i64UnboxRange : ∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk → exec b →
    ∀ dst src fail, .UnboxI64 dst src fail ∈ blk.instrs.val →
    ∀ vf lo hi, opt.facts.Facts.val facts fi dst = ok vf →
      opt.facts.int_range vf = ok (some (lo, hi)) →
      lo.val ≤ -(2 ^ 59 : Int) ∧ (2 ^ 59 - 1 : Int) ≤ hi.val
  i64OtherNoRange : ∀ (b : Nat) (blk : ssa.SsaBlock) (ins : ssa.SsaInstr),
    f.blocks.val[b]? = some blk → exec b → ins ∈ blk.instrs.val →
    (∀ d n, ins ≠ .ConstSmall d n) →
    (∀ d s fl, ins ≠ .UnboxI64 d s fl) →
    (∀ d s, ins ≠ .BoxI64 d s) →
    (∀ op d l r, ins = arithmeticRow op d l r → f.val_types.val[d.val]? ≠ some .Term) →
    ∀ d ∈ verifierDestinations ins,
      ∀ vf lo hi, opt.facts.Facts.val facts fi d = ok vf →
        opt.facts.int_range vf = ok (some (lo, hi)) → False
  branchEdgeUnrefined : ∀ (b : Nat) (blk : ssa.SsaBlock) (c : ssa.ValId)
      (t1 : ssa.BlockId) (a1 : Values) (t2 : ssa.BlockId) (a2 : Values)
      (arm : U32) (target : ssa.BlockId) (args : Values) (rf : opt.facts.EdgeRefine),
    f.blocks.val[b]? = some blk → exec b →
    blk.term = .Branch c t1 a1 t2 a2 →
    ((target = t1 ∧ args = a1 ∧ arm = opt.ir.ARM_THEN) ∨
     (target = t2 ∧ args = a2 ∧ arm = opt.ir.ARM_ELSE)) →
    opt.facts.refine_arm f defs.deref vals.deref blk.term arm = ok rf →
    rf.feasible = true ∧
    ∀ arg ∈ args.val, ∀ af loR hiR,
      opt.facts.edge_arg_fact rf vals.deref arg = ok af →
      opt.facts.int_range af = ok (some (loR, hiR)) →
      ∃ vfA loA hiA,
        opt.facts.Facts.val facts fi arg = ok vfA ∧
        opt.facts.int_range vfA = ok (some (loA, hiA)) ∧
        loR.val ≤ loA.val ∧ hiA.val ≤ hiR.val

/-- Helper: `edge_arg_fact rf vals arg = ok (vals.getD arg .Any)` whenever `rf.n = 0#usize`
(e.g. `EdgeRefine.new` returned by `refine_arm` on `.Jump`). -/
theorem edge_arg_fact_of_n_zero {facts : opt.facts.Facts} {fi : Usize}
    {vals : alloc.vec.Vec witness.ValFact} {rf : opt.facts.EdgeRefine}
    (hvals : facts.vals.val[fi.val]? = some vals) (hn : rf.n = 0#usize) (arg : ssa.ValId) :
    ∃ vf, opt.facts.edge_arg_fact rf vals.deref arg = ok vf ∧
      opt.facts.Facts.val facts fi arg = ok vf := by
  have hget : ∃ vf, opt.facts.get vals.deref arg = ok vf ∧ opt.facts.Facts.val facts fi arg = ok vf := by
    unfold opt.facts.Facts.val
    have hlt : fi.val < facts.vals.val.length := (List.getElem?_eq_some_iff.mp hvals).1
    have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec witness.ValFact))
        facts.vals fi = ok vals := by
      have hspec := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
        (alloc.vec.Vec.index_usize_spec facts.vals fi hlt)
      obtain ⟨r, hr, hrEq⟩ := hspec
      have : r = vals := Option.some.inj (hrEq.symm ▸ (List.getElem?_eq_getElem hlt).symm.trans hvals)
      exact this ▸ hr
    rw [hidx, bind_ok]
    unfold opt.facts.get
    simp only [lift, bind_ok]
    split
    · rename_i hargLt
      have hargLt' : arg.val < vals.val.length := by simpa [BeamcProofs.Ssa.deref_val, cast_usize] using hargLt
      have hspec := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
        (Slice.index_usize_spec vals.deref (UScalar.cast .Usize arg) (by simpa [BeamcProofs.Ssa.deref_val, cast_usize] using hargLt'))
      obtain ⟨vf, hvf, _⟩ := hspec
      exact ⟨vf, hvf, hvf⟩
    · exact ⟨.Any, rfl, rfl⟩
  obtain ⟨vf, hget1, hget2⟩ := hget
  refine ⟨vf, ?_, hget2⟩
  unfold opt.facts.edge_arg_fact
  rw [hget1, bind_ok]
  unfold opt.facts.edge_arg_fact_loop
  rw [loop.eq_1]
  simp [opt.facts.edge_arg_fact_loop.body, hn]

/-- Zero-overhead constructor when `facts` records no `SmallInt` ranges for `fi` and `f` has no
`.Branch` terminators. -/
def IntFactsInductive.ofNoRanges {f : ssa.SsaFunction} {facts : opt.facts.Facts} {fi : Usize}
    {defs : alloc.vec.Vec opt.cfg.DefSite} {vals : alloc.vec.Vec witness.ValFact}
    (hdefs : opt.cfg.def_sites f = ok defs)
    (hvals : facts.vals.val[fi.val]? = some vals)
    (hnoBranch : ∀ blk ∈ f.blocks.val, ∀ c t1 a1 t2 a2, blk.term ≠ .Branch c t1 a1 t2 a2)
    (hnoRange : ∀ v vf lo hi, opt.facts.Facts.val facts fi v = ok vf →
      opt.facts.int_range vf = ok (some (lo, hi)) → False) :
    IntFactsInductive f facts fi where
  exec _ := True
  defs := defs
  vals := vals
  defsEq := hdefs
  valsEq := hvals
  execEntry _ := trivial
  execFail _ _ _ _ _ _ _ _ _ := trivial
  constRange _ _ _ _ _ _ _ vf lo hi hvf hrg := False.elim (hnoRange _ vf lo hi hvf hrg)
  boxRange _ _ _ _ _ _ _ vf lo hi hvf hrg := False.elim (hnoRange _ vf lo hi hvf hrg)
  arithRange _ _ _ _ _ _ _ _ _ _ vf lo hi hvf hrg := False.elim (hnoRange _ vf lo hi hvf hrg)
  paramRange b blk arm target args tblk hblk _ hedge _ := by
    rcases hedge with ⟨hjump, rfl⟩ | ⟨c, t1, a1, t2, a2, hbr, _⟩
    · refine ⟨({ feasible := true, n := 0#usize,
                 vals := Array.repeat 3#usize core.num.U32.MAX,
                 facts := Array.repeat 3#usize witness.ValFact.Any } : opt.facts.EdgeRefine), ?_,
        fun _ => ⟨trivial, fun _ p _ _ _ vf lo hi hvf hrg =>
          False.elim (hnoRange p vf lo hi hvf hrg)⟩⟩
      simp [opt.facts.refine_arm, hjump, opt.facts.EdgeRefine.new]
    · exact False.elim (hnoBranch blk (List.mem_of_getElem? hblk) c t1 a1 t2 a2 hbr)
  i64EntryNoRange _ _ _ _ vf lo hi hvf hrg := hnoRange _ vf lo hi hvf hrg
  i64UnboxRange _ _ _ _ _ _ _ _ vf lo hi hvf hrg := False.elim (hnoRange _ vf lo hi hvf hrg)
  i64OtherNoRange _ _ _ _ _ _ _ _ _ _ _ _ vf lo hi hvf hrg := hnoRange _ vf lo hi hvf hrg
  branchEdgeUnrefined _ blk c t1 a1 t2 a2 _ _ _ _ hblk _ hbr _ _ :=
    False.elim (hnoBranch blk (List.mem_of_getElem? hblk) c t1 a1 t2 a2 hbr)

/-- No value in `f` is classified as `Kind.BitBin`, `Kind.BitUn`, or `Kind.Fix`
(bitwise and leaf-fixnum unboxing are outside the arithmetic/phi unboxing scope). -/
def NoBitOrFix (f : ssa.SsaFunction) (facts : opt.facts.Facts) (fi : Usize) : Prop :=
  (∀ eb p, f.blocks.val[0]? = some eb → p ∈ eb.params.val →
    opt.unbox.int_fact facts fi p = ok false) ∧
  (∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val,
    ∀ dsts op args fail, ins = .Prim dsts op args fail →
      opt.unbox.is_leaf_fix_instr ins = ok false ∧
      opt.unbox.classify_bit_prim f facts fi op args.deref fail = ok .No)

/-- Purely static structural well-formedness for `opt.unbox.unbox_ints` on `p`, `fi`, `facts`
(without `IntFactsInductive`; usable with both static `IntFactsInductive` and runtime
`FactSoundness.runtime_stack_sound` / `FactRuntime.checked_runtime_history`). -/
structure UnboxIntsProgramCoreWf (p : ssa.SsaProgram) (fi : Usize) (facts : opt.facts.Facts)
    (external : Exports) : Prop where
  idMatchesIndex : ∀ (i : Nat) (f : ssa.SsaFunction), p.functions.val[i]? = some f → f.id.val = i
  entryParamLenEq : ∀ f eb, p.functions.val[fi.val]? = some f →
    f.blocks.val[0]? = some eb → f.param_types.val.length = eb.params.val.length
  exportArityFi : ∀ m n a id, (CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = some id →
    id.val = fi.val → ∀ f, p.functions.val[fi.val]? = some f → a = f.param_types.val.length
  externalNoMod : ∀ f, p.functions.val[fi.val]? = some f →
    ∀ n a pc, external f.mod_atom.val n a = .function pc → False
  blocksBound : ∀ f, p.functions.val[fi.val]? = some f → f.blocks.val.length < 2 ^ 32
  instrsBound : ∀ f, p.functions.val[fi.val]? = some f →
    ∀ b ∈ f.blocks.val, b.instrs.val.length < 2 ^ 32
  valTypesBound : ∀ f, p.functions.val[fi.val]? = some f →
    f.val_types.val.length < 2 ^ 31
  defsUnique : ∀ f, p.functions.val[fi.val]? = some f →
    (f.blocks.val.flatMap verifierBlockDefinitions).Nodup
  defsInBounds : ∀ f, p.functions.val[fi.val]? = some f →
    ∀ v ∈ f.blocks.val.flatMap verifierBlockDefinitions, v.val < f.val_types.val.length
  usesInBounds : ∀ f, p.functions.val[fi.val]? = some f →
    ∀ b ∈ f.blocks.val,
      (∀ ins ∈ b.instrs.val, ∀ u ∈ allInstrOperands ins, u.val < f.val_types.val.length) ∧
      (∀ u ∈ allTermOperands b.term, u.val < f.val_types.val.length)
  boxReuseDom : ∀ f, p.functions.val[fi.val]? = some f → Nonempty (IntBoxReuseDom f)
  noBitOrFix : ∀ f, p.functions.val[fi.val]? = some f → NoBitOrFix f facts fi

/-- Purely static program-level well-formedness for `opt.unbox.unbox_ints` on `p`, `fi`, `facts`
with static `IntFactsInductive`. -/
structure UnboxIntsProgramWf (p : ssa.SsaProgram) (fi : Usize) (facts : opt.facts.Facts)
    (external : Exports) : Prop extends UnboxIntsProgramCoreWf p fi facts external where
  factsInductive : ∀ f, p.functions.val[fi.val]? = some f → Nonempty (IntFactsInductive f facts fi)

/-- Runtime range soundness at every reachable `arithmeticRow` site of function `fi` in `source`:
whenever `source` reaches `(b, pos)` executing `arithmeticRow op dst l r` and operand `arg ∈ {l, r}`
holds `FullVal.int z`, any `SmallInt lo hi` recorded for `arg` in `facts` bounds `z`.
Discharged directly from `FactSoundness.runtime_stack_sound` / `FactRuntime.checked_runtime_history`
with zero `hbranchUnref` / `hi64Entry` / `hi64Unbox` / `hi64Other` premises. -/
def IntArithOperandRangeSound {World : Type} (runtime : Runtime World) (source : Program)
    (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (facts : opt.facts.Facts) (fi : Usize) : Prop :=
  ∀ (s : State World) (b pos : Nat) (blk : ssa.SsaBlock) (op : U8) (dst l r : ssa.ValId),
    ProgramReachable runtime source s →
    s.frame.point.modAtom = f.mod_atom.val →
    f.blocks.val[b]? = some blk →
    blk.instrs.val[pos]? = some (arithmeticRow op dst l r) →
    s.frame.point.pc = CoreToFullSsa.blockPc f base b + pos →
    ∀ arg, (arg = l ∨ arg = r) →
      ∀ (z : Int), s.frame.regs (CoreToFullSsa.slot entry arg) = some (.int z) →
      ∀ vf lo hi, opt.facts.Facts.val facts fi arg = ok vf →
        opt.facts.int_range vf = ok (some (lo, hi)) →
        lo.val ≤ z ∧ z ≤ hi.val

/-! ### 2. `unbox_ints_loop0`: exact classification invariants -/

theorem classify_loop_invariants {fi nv0 : Usize} {facts : opt.facts.Facts}
    {defs : Definitions} {edges : Incoming} {g : opt.cfg.Cfg} {f : ssa.SsaFunction}
    {init kinds : Kinds}
    (hinit : init.val.length = nv0.val)
    (hrun : opt.unbox.unbox_ints_loop0 fi facts nv0 defs edges g init f 0#usize = ok kinds) :
    kinds.val.length = nv0.val ∧
    ∀ (v : Usize), v.val < nv0.val →
      ∃ k, kinds.val[v.val]? = some k ∧
        opt.unbox.classify_int_value f facts fi v defs.deref g edges.deref = ok k := by
  unfold opt.unbox.unbox_ints_loop0 at hrun
  refine loop_partial _
    (fun (ks, i) => ks.val.length = nv0.val ∧ i.val ≤ nv0.val ∧
      ∀ (v : Usize), v.val < i.val →
        ∃ k, ks.val[v.val]? = some k ∧
          opt.unbox.classify_int_value f facts fi v defs.deref g edges.deref = ok k)
    (fun ks => ks.val.length = nv0.val ∧
      ∀ (v : Usize), v.val < nv0.val →
        ∃ k, ks.val[v.val]? = some k ∧
          opt.unbox.classify_int_value f facts fi v defs.deref g edges.deref = ok k)
    ?_ _ ⟨hinit, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩ _ hrun
  rintro ⟨ks, i⟩ ⟨hlen, hle, hprev⟩
  constructor
  · intro out hstop
    simp only [opt.unbox.unbox_ints_loop0.body] at hstop
    split at hstop
    · simp [bind_eq_ok] at hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hi : i.val = nv0.val := by scalar_tac
      exact ⟨hlen, fun v hv => hprev v (by omega)⟩
  · rintro ⟨ks', j⟩ hstep
    simp only [opt.unbox.unbox_ints_loop0.body] at hstep
    split at hstep
    · rename_i hlt
      obtain ⟨k, hk, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨⟨_, put⟩, hmut, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨_, hinc, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      obtain ⟨_, rfl⟩ := Specret.open_row hmut
      have hj := add1_ok _ _ hinc
      have hltNat : i.val < nv0.val := hlt
      refine ⟨by rw [alloc.vec.Vec.set_val_eq, List.length_set, hlen], by omega, ?_⟩
      intro v hv
      by_cases hvi : v.val = i.val
      · have hveq : v = i := UScalar.eq_of_val_eq hvi
        subst hveq
        refine ⟨k, ?_, hk⟩
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (by omega)]
      · have hvPrev : v.val < i.val := by omega
        obtain ⟨kv, hkv, hclv⟩ := hprev v hvPrev
        refine ⟨kv, ?_, hclv⟩
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hvi), hkv]
    · cases Result.ok_injective hstep

/-- Every `Kind ≠ .No` produced by `classify_int_value` implies `val_types[v] = .Term` and
precisely characterizes the defining site in `f`. -/
private def ClassifiedKind (f : ssa.SsaFunction) (facts : opt.facts.Facts) (fi v : Usize)
    (defs : Definitions) (k : opt.unbox.Kind) : Prop :=
  match k with
  | .No => False
  | .Param => ∃ b pos, defs.val[v.val]? = some (.Param b pos) ∧ b.val ≠ 0
  | .Const c => ∃ b idx blk dst,
      defs.val[v.val]? = some (.Instr b idx) ∧
      f.blocks.val[b.val]? = some blk ∧
      blk.instrs.val[idx.val]? = some (.ConstSmall dst c)
  | .Box raw => ∃ b idx blk dst,
      defs.val[v.val]? = some (.Instr b idx) ∧
      f.blocks.val[b.val]? = some blk ∧
      blk.instrs.val[idx.val]? = some (.BoxI64 dst raw)
  | .Arith op l r => ∃ b idx blk dst,
      defs.val[v.val]? = some (.Instr b idx) ∧
      f.blocks.val[b.val]? = some blk ∧
      blk.instrs.val[idx.val]? = some (arithmeticRow op dst l r) ∧
      Nonempty (ArithmeticFacts facts fi op l r)
  | .BitBin bop l r => ∃ b idx blk dsts op args fail,
      defs.val[v.val]? = some (.Instr b idx) ∧
      f.blocks.val[b.val]? = some blk ∧
      blk.instrs.val[idx.val]? = some (.Prim dsts op args fail) ∧
      opt.unbox.classify_bit_prim f facts fi op args.deref fail = ok (.BitBin bop l r)
  | .BitUn bop x => ∃ b idx blk dsts op args fail,
      defs.val[v.val]? = some (.Instr b idx) ∧
      f.blocks.val[b.val]? = some blk ∧
      blk.instrs.val[idx.val]? = some (.Prim dsts op args fail) ∧
      opt.unbox.classify_bit_prim f facts fi op args.deref fail = ok (.BitUn bop x)
  | .Div l r => ∃ b idx blk dsts op args fail,
      defs.val[v.val]? = some (.Instr b idx) ∧
      f.blocks.val[b.val]? = some blk ∧
      blk.instrs.val[idx.val]? = some (.Prim dsts op args fail) ∧
      opt.unbox.classify_bit_prim f facts fi op args.deref fail = ok (.Div l r)
  | .Rem l r => ∃ b idx blk dsts op args fail,
      defs.val[v.val]? = some (.Instr b idx) ∧
      f.blocks.val[b.val]? = some blk ∧
      blk.instrs.val[idx.val]? = some (.Prim dsts op args fail) ∧
      opt.unbox.classify_bit_prim f facts fi op args.deref fail = ok (.Rem l r)
  | .Fix =>
      (∃ pos, defs.val[v.val]? = some (.Param 0#u32 pos) ∧
        opt.unbox.int_fact facts fi (UScalar.cast .U32 v) = ok true) ∨
      (∃ b idx blk dsts op args fail,
        defs.val[v.val]? = some (.Instr b idx) ∧
        f.blocks.val[b.val]? = some blk ∧
        blk.instrs.val[idx.val]? = some (.Prim dsts op args fail) ∧
        opt.unbox.is_leaf_fix_instr (.Prim dsts op args fail) = ok true ∧
        opt.unbox.int_fact facts fi (UScalar.cast .U32 v) = ok true)

theorem classify_int_value_ne_no {f : ssa.SsaFunction} {facts : opt.facts.Facts} {fi v : Usize}
    {defs : Definitions} {g : opt.cfg.Cfg} {edges : Incoming} {k : opt.unbox.Kind}
    (hcl : opt.unbox.classify_int_value f facts fi v defs.deref g edges.deref = ok k)
    (hne : k ≠ .No) :
    f.val_types.val[v.val]? = some .Term ∧
    ClassifiedKind f facts fi v defs k := by
  unfold opt.unbox.classify_int_value at hcl
  obtain ⟨vt, hvt, hcl1⟩ := (bind_eq_ok _ _ _).mp hcl
  obtain ⟨bNe, hbNe, hcl2⟩ := (bind_eq_ok _ _ _).mp hcl1
  have hvtAt := Specret.read_row hvt
  cases bNe
  · simp only [Bool.false_eq_true, ↓reduceIte] at hcl2
    have hvtTerm : vt = .Term := by
      cases vt <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        ssa.ValType.Insts.CoreCmpPartialEqValType.eq,
        ssa.ValType.read_discriminant] at hbNe ⊢
    subst hvtTerm
    refine ⟨hvtAt, ?_⟩
    obtain ⟨ds, hds, hcl3⟩ := (bind_eq_ok _ _ _).mp hcl2
    have hdsAt : defs.val[v.val]? = some ds := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, BeamcProofs.Ssa.deref_val] at hds
      cases hget : defs.val[v.val]? with
      | none => simp [hget] at hds
      | some d' => simp [hget] at hds; subst hds; rfl
    cases ds with
    | Undef => cases Result.ok_injective hcl3; exact absurd rfl hne
    | Multi => cases Result.ok_injective hcl3; exact absurd rfl hne
    | Param blk pos =>
      simp only [lift, bind_ok] at hcl3
      have hfixBranch : ∀ {h : (if (UScalar.cast .Usize blk : Usize) = 0#usize then do
            let b3 ← opt.unbox.int_fact facts fi (UScalar.cast .U32 v)
            if b3 = true then ok opt.unbox.Kind.Fix else ok opt.unbox.Kind.No
          else ok opt.unbox.Kind.No) = ok k},
          ClassifiedKind f facts fi v defs k := by
        intro h
        by_cases h0 : (UScalar.cast .Usize blk : Usize) = 0#usize
        · rw [ite_eq_left h0] at h
          obtain ⟨bf, hbf, h⟩ := (bind_eq_ok _ _ _).mp h
          cases bf
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases Result.ok_injective h; exact absurd rfl hne
          · simp only [↓reduceIte] at h
            cases Result.ok_injective h
            have hblk0 : blk = 0#u32 := UScalar.eq_of_val_eq (by
              have := congrArg UScalar.val h0; rwa [cast_usize] at this)
            subst hblk0
            exact .inl ⟨pos, hdsAt, hbf⟩
        · rw [ite_eq_right h0] at h
          cases Result.ok_injective h; exact absurd rfl hne
      by_cases hnz : (UScalar.cast .Usize blk : Usize) != 0#usize
      · simp only [hnz, ↓reduceIte] at hcl3
        obtain ⟨br, _, hcl4⟩ := (bind_eq_ok _ _ _).mp hcl3
        cases br
        · simp only [Bool.false_eq_true, ↓reduceIte] at hcl4
          exact hfixBranch (h := hcl4)
        · simp only [↓reduceIte] at hcl4
          obtain ⟨es, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl4
          obtain ⟨bemp, _, hcl6⟩ := (bind_eq_ok _ _ _).mp hcl5
          cases bemp
          · simp only [Bool.false_eq_true, ↓reduceIte] at hcl6
            cases Result.ok_injective hcl6
            have hbnz : blk.val ≠ 0 := by
              intro h0; simp only [bne_iff_ne, ne_eq] at hnz
              exact hnz (UScalar.eq_of_val_eq (by rw [cast_usize]; exact h0))
            exact ⟨blk, pos, hdsAt, hbnz⟩
          · simp only [↓reduceIte] at hcl6
            exact hfixBranch (h := hcl6)
      · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at hcl3
        exact hfixBranch (h := hcl3)
    | Instr blk idx =>
      simp only [lift, bind_ok] at hcl3
      obtain ⟨sb, hsb, hcl4⟩ := (bind_eq_ok _ _ _).mp hcl3
      obtain ⟨si, hsi, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl4
      have hsbAt : f.blocks.val[blk.val]? = some sb := by
        have h := Specret.read_row hsb; rwa [cast_usize] at h
      have hsiAt : sb.instrs.val[idx.val]? = some si := by
        have h := Specret.read_row hsi; rwa [cast_usize] at h
      cases si
      all_goals try (cases Result.ok_injective hcl5; exact absurd rfl hne)
      case Prim dsts op args fail =>
        dsimp only at hcl5
        obtain ⟨kb, hkb, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
        obtain ⟨bkb, hbkb, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
        cases bkb
        · simp only [Bool.false_eq_true, ↓reduceIte] at hcl5
          obtain ⟨blf, hblf, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
          cases blf
          · simp only [Bool.false_eq_true, ↓reduceIte] at hcl5
            cases Result.ok_injective hcl5; exact absurd rfl hne
          · simp only [↓reduceIte] at hcl5
            obtain ⟨bf, hbf, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
            cases bf
            · simp only [Bool.false_eq_true, ↓reduceIte] at hcl5
              cases Result.ok_injective hcl5; exact absurd rfl hne
            · simp only [↓reduceIte] at hcl5
              have hkFix : k = .Fix := (Result.ok_injective hcl5).symm
              subst hkFix
              exact .inr ⟨blk, idx, sb, dsts, op, args, fail, hdsAt, hsbAt, hsiAt, hblf, hbf⟩
        · simp only [↓reduceIte] at hcl5
          cases Result.ok_injective hcl5
          have hkbBit : (∃ bop l r, k = .BitBin bop l r) ∨ (∃ bop x, k = .BitUn bop x) ∨
              (∃ l r, k = .Div l r) ∨ (∃ l r, k = .Rem l r) := by
            unfold opt.unbox.classify_bit_prim at hkb
            dsimp only at hkb
            split at hkb
            · cases Result.ok_injective hkb; exact absurd rfl hne
            · unfold opt.unbox.classify_bit_prim_loop at hkb
              refine loop_partial _ (fun _ => True)
                (fun r => r ≠ .No → (∃ bop l r', r = .BitBin bop l r') ∨ (∃ bop x, r = .BitUn bop x) ∨
                  (∃ l r', r = .Div l r') ∨ (∃ l r', r = .Rem l r'))
                ?_ _ trivial _ hkb hne
              intro st _
              constructor
              · intro out hstop hne'
                unfold opt.unbox.classify_bit_prim_loop.body at hstop
                dsimp only at hstop
                split at hstop
                · simp only [bind_eq_ok] at hstop
                  rcases hstop with ⟨_, _, _, _, _, _, b, _, h⟩
                  cases b
                  · simp only [Bool.false_eq_true, ↓reduceIte, bind_eq_ok] at h
                    rcases h with ⟨_, _, h⟩; cases Result.ok_injective h
                  · simp only [↓reduceIte] at h
                    cases Result.ok_injective h; exact absurd rfl hne'
                · cases op with
                  | TypeTest _ | IsFunctionArity | TestArity _ | IsTaggedTuple _ _ | IsNativeRecord _
                  | IsRecordAccessible | Cmp _ | HasMapFields | TupleSetElement _ | UpdateRecord _ _ _
                  | MapGetElements | MapPutAssoc | MapPutExact | PutRecord _ _ _ | GetRecordElements _
                  | GetRecordField _ _ | GetException | CatchValue | BuildStacktrace | RawRaise
                  | ReRaise | Raise _ | FloatFromTerm | FloatUnbox | FloatBox | FloatArith _
                  | FloatArithUnchecked _ | FloatCmp _ | FloatTrunc _ _ | IntBitOp _
                  | CheckTimeout | RecvNext | RecvTimeout | RecvMarkerReserve | RecvMarkerBind
                  | RecvMarkerUse | RecvMarkerClear | BsStartMatch | BsGetPosition | BsSetPosition
                  | BsGetTail | BsTestTail _ | BsTestUnit _ | BsEnsureAtLeast _ _
                  | BsEnsureExactly _ | BsMatchString _ _ | BsEqual _ _ | BsGet _ _ _
                  | BsSkip _ _ _ | BsInitWritable | BsCreateBin _ _ | NifStart =>
                    cases Result.ok_injective hstop; exact absurd rfl hne'
                  | Bif ib _ _ =>
                    cases ib with
                    | Band | Bor | Bxor =>
                      dsimp only at hstop
                      split at hstop
                      · obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                        obtain ⟨b0, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                        cases b0
                        · simp only [Bool.false_eq_true, ↓reduceIte] at hstop
                          cases Result.ok_injective hstop; exact absurd rfl hne'
                        · simp only [↓reduceIte] at hstop
                          obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                          obtain ⟨b1, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                          cases b1
                          · simp only [Bool.false_eq_true, ↓reduceIte] at hstop
                            cases Result.ok_injective hstop; exact absurd rfl hne'
                          · simp only [↓reduceIte] at hstop
                            cases Result.ok_injective hstop; exact .inl ⟨_, _, _, rfl⟩
                      · cases Result.ok_injective hstop; exact absurd rfl hne'
                    | Bsl =>
                      dsimp only at hstop
                      split at hstop
                      · obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                        obtain ⟨b0, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                        cases b0
                        · simp only [Bool.false_eq_true, ↓reduceIte] at hstop
                          cases Result.ok_injective hstop; exact absurd rfl hne'
                        · simp only [↓reduceIte] at hstop
                          obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                          obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                          obtain ⟨o, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                          cases o with
                          | none => cases Result.ok_injective hstop; exact absurd rfl hne'
                          | some p =>
                            rcases p with ⟨k1, k2⟩
                            change (if k1 = k2 then _ else _) = ok (done out) at hstop
                            split at hstop
                            · split at hstop
                              · obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                                obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                                cases Result.ok_injective hstop; exact .inr (.inl ⟨_, _, rfl⟩)
                              · split at hstop
                                · obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                                  obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                                  obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                                  obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                                  split at hstop
                                  · obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                                    cases Result.ok_injective hstop; exact .inr (.inl ⟨_, _, rfl⟩)
                                  · cases Result.ok_injective hstop; exact absurd rfl hne'
                                · cases Result.ok_injective hstop; exact absurd rfl hne'
                            · cases Result.ok_injective hstop; exact absurd rfl hne'
                      · cases Result.ok_injective hstop; exact absurd rfl hne'
                    | Bsr =>
                      dsimp only at hstop
                      split at hstop
                      · obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                        obtain ⟨b0, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                        cases b0
                        · simp only [Bool.false_eq_true, ↓reduceIte] at hstop
                          cases Result.ok_injective hstop; exact absurd rfl hne'
                        · simp only [↓reduceIte] at hstop
                          obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                          obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                          obtain ⟨o, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                          cases o with
                          | none => cases Result.ok_injective hstop; exact absurd rfl hne'
                          | some p =>
                            rcases p with ⟨k1, k2⟩
                            change (if k1 = k2 then _ else _) = ok (done out) at hstop
                            split at hstop
                            · obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                              split at hstop
                              · obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                                obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                                cases Result.ok_injective hstop; exact .inr (.inl ⟨_, _, rfl⟩)
                              · split at hstop
                                · obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                                  obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                                  obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                                  obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                                  split at hstop
                                  · obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                                    cases Result.ok_injective hstop; exact .inr (.inl ⟨_, _, rfl⟩)
                                  · cases Result.ok_injective hstop; exact absurd rfl hne'
                                · cases Result.ok_injective hstop; exact absurd rfl hne'
                            · cases Result.ok_injective hstop; exact absurd rfl hne'
                      · cases Result.ok_injective hstop; exact absurd rfl hne'
                    | Bnot =>
                      dsimp only at hstop
                      split at hstop
                      · obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                        obtain ⟨b0, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                        cases b0
                        · simp only [Bool.false_eq_true, ↓reduceIte] at hstop
                          cases Result.ok_injective hstop; exact absurd rfl hne'
                        · simp only [↓reduceIte] at hstop
                          cases Result.ok_injective hstop; exact .inr (.inl ⟨_, _, rfl⟩)
                      · cases Result.ok_injective hstop; exact absurd rfl hne'
                    | Rem =>
                      dsimp only at hstop
                      split at hstop
                      · obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                        obtain ⟨b0, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                        cases b0
                        · simp only [Bool.false_eq_true, ↓reduceIte] at hstop
                          cases Result.ok_injective hstop; exact absurd rfl hne'
                        · simp only [↓reduceIte] at hstop
                          obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                          obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                          obtain ⟨o, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                          cases o with
                          | none => cases Result.ok_injective hstop; exact absurd rfl hne'
                          | some p =>
                            rcases p with ⟨lo, hi⟩
                            change (if lo > 0#i64 then _ else _) = _ at hstop
                            split at hstop
                            · cases Result.ok_injective hstop; exact .inr (.inr (.inr ⟨_, _, rfl⟩))
                            · split at hstop
                              · cases Result.ok_injective hstop; exact .inr (.inr (.inr ⟨_, _, rfl⟩))
                              · cases Result.ok_injective hstop; exact absurd rfl hne'
                      · cases Result.ok_injective hstop; exact absurd rfl hne'
                    | Div =>
                      dsimp only at hstop
                      split at hstop
                      · obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                        obtain ⟨b0, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                        cases b0
                        · simp only [Bool.false_eq_true, ↓reduceIte] at hstop
                          cases Result.ok_injective hstop; exact absurd rfl hne'
                        · simp only [↓reduceIte] at hstop
                          obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                          obtain ⟨_, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                          obtain ⟨o, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
                          cases o with
                          | none => cases Result.ok_injective hstop; exact absurd rfl hne'
                          | some p =>
                            rcases p with ⟨lo, hi⟩
                            change (if lo > 0#i64 then _ else _) = _ at hstop
                            split at hstop
                            · cases Result.ok_injective hstop; exact .inr (.inr (.inl ⟨_, _, rfl⟩))
                            · split at hstop
                              · cases Result.ok_injective hstop; exact .inr (.inr (.inl ⟨_, _, rfl⟩))
                              · cases Result.ok_injective hstop; exact absurd rfl hne'
                      · cases Result.ok_injective hstop; exact absurd rfl hne'
                    | Element | TupleSize | Hd | Tl | ByteSize | BitSize | MathSqrt | Trunc =>
                      cases Result.ok_injective hstop; exact absurd rfl hne'
              · intro _ _; trivial
          rcases hkbBit with ⟨bop, l, r, rfl⟩ | ⟨bop, x, rfl⟩ | ⟨l, r, rfl⟩ | ⟨l, r, rfl⟩
          · exact ⟨blk, idx, sb, dsts, op, args, fail, hdsAt, hsbAt, hsiAt, hkb⟩
          · exact ⟨blk, idx, sb, dsts, op, args, fail, hdsAt, hsbAt, hsiAt, hkb⟩
          · exact ⟨blk, idx, sb, dsts, op, args, fail, hdsAt, hsbAt, hsiAt, hkb⟩
          · exact ⟨blk, idx, sb, dsts, op, args, fail, hdsAt, hsbAt, hsiAt, hkb⟩
      case ConstSmall dst c =>
        cases Result.ok_injective hcl5
        exact ⟨blk, idx, sb, dst, hdsAt, hsbAt, hsiAt⟩
      case BoxI64 dst raw =>
        cases Result.ok_injective hcl5
        exact ⟨blk, idx, sb, dst, hdsAt, hsbAt, hsiAt⟩
      case Add dst l r o =>
        cases o with
        | some _ => cases Result.ok_injective hcl5; exact absurd rfl hne
        | none =>
          have hkArith : k = .Arith 0#u8 l r := by
            unfold opt.unbox.arith at hcl5
            obtain ⟨lf, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
            obtain ⟨rf, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
            obtain ⟨lr, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
            obtain ⟨rr, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
            cases lr with
            | none => cases Result.ok_injective hcl5; exact absurd rfl hne
            | some lr =>
              cases rr with
              | none => cases Result.ok_injective hcl5; exact absurd rfl hne
              | some rr =>
                obtain ⟨lb, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
                cases lb with
                | false => cases Result.ok_injective hcl5; exact absurd rfl hne
                | true =>
                  obtain ⟨rb, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
                  cases rb with
                  | false => cases Result.ok_injective hcl5; exact absurd rfl hne
                  | true =>
                    obtain ⟨res, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
                    cases res with
                    | none => cases Result.ok_injective hcl5; exact absurd rfl hne
                    | some _ => exact (Result.ok_injective hcl5).symm
          subst hkArith
          exact ⟨blk, idx, sb, dst, hdsAt, hsbAt, by simpa [arithmeticRow] using hsiAt,
            arithmetic_facts hcl5⟩
      case Sub dst l r o =>
        cases o with
        | some _ => cases Result.ok_injective hcl5; exact absurd rfl hne
        | none =>
          have hkArith : k = .Arith 1#u8 l r := by
            unfold opt.unbox.arith at hcl5
            obtain ⟨lf, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
            obtain ⟨rf, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
            obtain ⟨lr, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
            obtain ⟨rr, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
            cases lr with
            | none => cases Result.ok_injective hcl5; exact absurd rfl hne
            | some lr =>
              cases rr with
              | none => cases Result.ok_injective hcl5; exact absurd rfl hne
              | some rr =>
                obtain ⟨lb, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
                cases lb with
                | false => cases Result.ok_injective hcl5; exact absurd rfl hne
                | true =>
                  obtain ⟨rb, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
                  cases rb with
                  | false => cases Result.ok_injective hcl5; exact absurd rfl hne
                  | true =>
                    obtain ⟨res, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
                    cases res with
                    | none => cases Result.ok_injective hcl5; exact absurd rfl hne
                    | some _ => exact (Result.ok_injective hcl5).symm
          subst hkArith
          exact ⟨blk, idx, sb, dst, hdsAt, hsbAt, by simpa [arithmeticRow] using hsiAt,
            arithmetic_facts hcl5⟩
      case Mul dst l r o =>
        cases o with
        | some _ => cases Result.ok_injective hcl5; exact absurd rfl hne
        | none =>
          have hkArith : k = .Arith 2#u8 l r := by
            unfold opt.unbox.arith at hcl5
            obtain ⟨lf, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
            obtain ⟨rf, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
            obtain ⟨lr, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
            obtain ⟨rr, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
            cases lr with
            | none => cases Result.ok_injective hcl5; exact absurd rfl hne
            | some lr =>
              cases rr with
              | none => cases Result.ok_injective hcl5; exact absurd rfl hne
              | some rr =>
                obtain ⟨lb, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
                cases lb with
                | false => cases Result.ok_injective hcl5; exact absurd rfl hne
                | true =>
                  obtain ⟨rb, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
                  cases rb with
                  | false => cases Result.ok_injective hcl5; exact absurd rfl hne
                  | true =>
                    obtain ⟨res, _, hcl5⟩ := (bind_eq_ok _ _ _).mp hcl5
                    cases res with
                    | none => cases Result.ok_injective hcl5; exact absurd rfl hne
                    | some _ => exact (Result.ok_injective hcl5).symm
          subst hkArith
          exact ⟨blk, idx, sb, dst, hdsAt, hsbAt, by simpa [arithmeticRow] using hsiAt,
            arithmetic_facts hcl5⟩
  · simp only [↓reduceIte] at hcl2
    cases Result.ok_injective hcl2; exact absurd rfl hne

/-! ### 3. `unbox_ints_loop1` + `loop2`: `live` members have `kinds[v] ≠ .No` -/

private theorem seed_only_non_no {nv0 : Usize} {kinds : Kinds} {empty seeds : opt.util.BitSet}
    {pastSeeds : Usize}
    (hempty : opt.util.BitSet.new nv0 = ok empty)
    (hseed : opt.unbox.unbox_ints_loop1 nv0 kinds empty 0#usize = ok (seeds, pastSeeds)) :
    ∀ v : Nat, bmem seeds v = true → v < nv0.val ∧ ∃ k, kinds.val[v]? = some k ∧ k ≠ .No := by
  obtain ⟨e0, he0, he0Mem⟩ := new_spec nv0
  cases Result.ok_injective (he0.symm.trans hempty)
  unfold opt.unbox.unbox_ints_loop1 at hseed
  refine loop_partial _
    (fun (cu, _) => ∀ v : Nat, bmem cu v = true → v < nv0.val ∧ ∃ k, kinds.val[v]? = some k ∧ k ≠ .No)
    (fun (cu, _) => ∀ v : Nat, bmem cu v = true → v < nv0.val ∧ ∃ k, kinds.val[v]? = some k ∧ k ≠ .No)
    ?_ _ (fun v hv => by rw [he0Mem] at hv; cases hv) _ hseed
  rintro ⟨cu, i⟩ hinv
  constructor
  · intro out hstop
    simp only [opt.unbox.unbox_ints_loop1.body] at hstop
    split at hstop
    · simp [bind_eq_ok] at hstop
    · cases Result.ok_injective hstop; exact hinv
  · rintro ⟨cu', j⟩ hstep
    simp only [opt.unbox.unbox_ints_loop1.body] at hstep
    split at hstep
    · rename_i hlt
      obtain ⟨k, hk, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨bNe, hbNe, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨cu1, hcu1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      cases bNe
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcu1
        cases Result.ok_injective hcu1; exact hinv
      · simp only [↓reduceIte] at hcu1
        obtain ⟨⟨_, cu1'⟩, hins, hcu1⟩ := (bind_eq_ok _ _ _).mp hcu1
        cases Result.ok_injective hcu1
        have hkNe : k ≠ .No := by
          cases k <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
            opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq,
            opt.unbox.Kind.read_discriminant] at hbNe ⊢
        obtain ⟨cu1'', hins', hmem'⟩ := insert_spec cu i
        have hEq : cu' = cu1'' := congrArg Prod.snd (Result.ok_injective (hins.symm.trans hins'))
        subst hEq
        intro v hv
        rw [hmem'] at hv
        by_cases hvi : v = i.val
        · subst hvi; exact ⟨hlt, k, Specret.read_row hk, hkNe⟩
        · simp [hvi] at hv; exact hinv v hv
    · cases Result.ok_injective hstep

set_option maxHeartbeats 800000 in
private theorem close_inner_subset {functions : Functions} {fi nv0 : Usize}
    {defs : Definitions} {edges : Incoming} {kinds : Kinds}
    {live after : opt.util.BitSet} {last : Usize} {changed : Bool}
    (hrun : opt.unbox.unbox_ints_loop2_loop0 functions fi nv0 defs edges kinds live 0#usize false =
      ok (after, last, changed)) :
    ∀ v : Nat, bmem after v = true → bmem live v = true := by
  unfold opt.unbox.unbox_ints_loop2_loop0 at hrun
  refine loop_partial _
    (fun (cu, _, _) => ∀ v : Nat, bmem cu v = true → bmem live v = true)
    (fun (cu, _, _) => ∀ v : Nat, bmem cu v = true → bmem live v = true)
    ?_ _ (fun _ h => h) _ hrun
  rintro ⟨cu, i, ch⟩ hinv
  constructor
  · intro out hstop
    simp only [opt.unbox.unbox_ints_loop2_loop0.body] at hstop
    by_cases hlt : i < nv0
    · rw [ite_eq_left hlt] at hstop
      obtain ⟨p, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
      cases p
      · simp [bind_eq_ok] at hstop
      · simp only [↓reduceIte] at hstop
        obtain ⟨k, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
        cases k <;> simp [bind_eq_ok] at hstop
    · rw [ite_eq_right hlt] at hstop
      cases Result.ok_injective hstop; exact hinv
  · rintro ⟨cu', j, ch'⟩ hstep
    have hclear_sub : ∀ {keep : Bool} {ch1 : Bool} {res : opt.util.BitSet × Bool},
        (if keep then ok (cu, ch) else do let c ← opt.util.BitSet.clear_bit cu i; ok (c, true)) =
          ok res → ∀ v, bmem res.1 v = true → bmem live v = true := by
      intro keep ch1 res hcl
      cases keep
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcl
        obtain ⟨c, hc, hcl⟩ := (bind_eq_ok _ _ _).mp hcl
        cases Result.ok_injective hcl
        obtain ⟨c', hc', hmem'⟩ := clear_spec cu i
        cases Result.ok_injective (hc.symm.trans hc')
        intro v hv
        rw [hmem'] at hv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        exact hinv v hv.1
      · simp only [↓reduceIte] at hcl
        cases Result.ok_injective hcl; exact hinv
    simp only [opt.unbox.unbox_ints_loop2_loop0.body] at hstep
    split at hstep
    · obtain ⟨p, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases p
      · simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        cases Result.ok_injective hstep; exact hinv
      · simp only [↓reduceIte] at hstep
        obtain ⟨k, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        cases k with
        | No | Box _ | Const _ | Fix =>
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          cases Result.ok_injective hstep; exact hinv
        | Arith _ _ _ | Div _ _ | Rem _ _ | BitBin _ _ _ =>
          simp only [lift, bind_ok] at hstep
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨res, hres, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          cases Result.ok_injective hstep
          exact hclear_sub (ch1 := ch) hres
        | BitUn _ _ =>
          simp only [lift, bind_ok] at hstep
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨res, hres, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          cases Result.ok_injective hstep
          exact hclear_sub (ch1 := ch) hres
        | Param =>
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨res, hres, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          cases Result.ok_injective hstep
          exact hclear_sub (ch1 := ch) hres
    · cases Result.ok_injective hstep

theorem IntAnalysis.live_ne_no {p : ssa.SsaProgram} {fi : Usize} {facts : opt.facts.Facts}
    (analysis : IntAnalysis p fi facts) {v : ssa.ValId} (hknown : Known analysis.live v) :
    v.val < analysis.original.val_types.val.length ∧
    ∃ k, analysis.kinds.val[v.val]? = some k ∧ k ≠ .No := by
  have hsub : ∀ u : Nat, bmem analysis.live u = true → bmem analysis.seeds u = true := by
    have hrun := analysis.close
    unfold opt.unbox.unbox_ints_loop2 at hrun
    refine loop_partial _
      (fun (cu, _, _) => ∀ u : Nat, bmem cu u = true → bmem analysis.seeds u = true)
      (fun cu => ∀ u : Nat, bmem cu u = true → bmem analysis.seeds u = true)
      ?_ _ (fun _ h => h) _ hrun
    rintro ⟨cu, _, ch⟩ hinv
    constructor
    · intro out hstop
      unfold opt.unbox.unbox_ints_loop2.body at hstop
      cases ch <;> simp only [Bool.false_eq_true, ↓reduceIte] at hstop
      · cases Result.ok_injective hstop; exact hinv
      · simp [bind_eq_ok] at hstop
    · rintro ⟨cu', _, ch'⟩ hstep
      unfold opt.unbox.unbox_ints_loop2.body at hstep
      cases ch <;> simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      · cases Result.ok_injective hstep
      · obtain ⟨⟨cu1, last1, ch1⟩, hsweep, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        cases Result.ok_injective hstep
        intro u hu
        exact hinv u (close_inner_subset hsweep u hu)
  have hbm : bmem analysis.live v.val = true := by
    unfold Known at hknown
    rw [contains_eq] at hknown
    have h1 := Result.ok_injective hknown
    rwa [cast_usize] at h1
  exact seed_only_non_no analysis.allocateLive analysis.seed v.val (hsub v.val hbm)

/-! ### 3b. `NoBitOrFix` eliminates `BitBin`, `BitUn`, `Fix`, `anyFix`, and `prunedLive` drift -/

theorem int_rewrite_no_fix {p q : ssa.SsaProgram} {fi : Usize}
    {facts updated : opt.facts.Facts} {count : U32} {external : Exports}
    (edit : IntRewrite p q fi facts updated count)
    (hpwf : UnboxIntsProgramCoreWf p fi facts external) :
    edit.anyFix = false ∧ edit.prunedLive = edit.analysis.live ∧
    edit.preRewriteBlocks = edit.grown.blocks ∧
    (∀ (v : Nat) (k : opt.unbox.Kind),
      edit.analysis.kinds.val[v]? = some k →
      (∀ op l r, k ≠ .BitBin op l r) ∧ (∀ op x, k ≠ .BitUn op x) ∧ k ≠ .Fix ∧
      (∀ l r, k ≠ .Div l r) ∧ (∀ l r, k ≠ .Rem l r)) := by
  have hno := hpwf.noBitOrFix _ edit.analysis.originalAt
  have huniq := hpwf.defsUnique _ edit.analysis.originalAt
  have hdefInB := hpwf.defsInBounds _ edit.analysis.originalAt
  have hvtB := hpwf.valTypesBound _ edit.analysis.originalAt
  have hinitK : edit.analysis.initialKinds.val.length = edit.analysis.original.val_types.val.length := by
    obtain ⟨out, hspec, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
      (alloc.vec.Vec.resize_spec opt.unbox.Kind.Insts.CoreCloneClone
        (alloc.vec.Vec.new opt.unbox.Kind) edit.analysis.original.val_types.len .No (by rfl))
    cases Result.ok_injective (hspec.symm.trans edit.analysis.allocateKinds)
    simp [hval, alloc.vec.Vec.new]
  obtain ⟨hkindLen, hkindCl⟩ := classify_loop_invariants hinitK edit.analysis.classify
  have hnoKinds : ∀ (v : Nat) (k : opt.unbox.Kind),
      edit.analysis.kinds.val[v]? = some k →
      (∀ op l r, k ≠ .BitBin op l r) ∧ (∀ op x, k ≠ .BitUn op x) ∧ k ≠ .Fix ∧
      (∀ l r, k ≠ .Div l r) ∧ (∀ l r, k ≠ .Rem l r) := by
    intro v k hk
    have hvLt : v < edit.analysis.original.val_types.val.length := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      have hlenEq : edit.analysis.original.val_types.len.val =
          edit.analysis.original.val_types.val.length := rfl
      omega
    let vu : Usize := UScalar.ofNatCore v (by scalar_tac)
    have hvuVal : vu.val = v := rfl
    obtain ⟨k', hk', hcl⟩ := hkindCl vu (by rw [hvuVal]; exact hvLt)
    rw [hvuVal] at hk'; cases Option.some.inj (hk'.symm.trans hk)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro op l r heq
      subst heq
      obtain ⟨_, b, idx, blk, dsts, pop, args, fail, _, hblk, hins, hcb⟩ :=
        classify_int_value_ne_no hcl (by intro h; cases h)
      have hbad := (hno.2 blk (List.mem_of_getElem? hblk) _ (List.mem_of_getElem? hins) dsts pop args fail rfl).2
      cases Result.ok_injective (hcb.symm.trans hbad)
    · intro op x heq
      subst heq
      obtain ⟨_, b, idx, blk, dsts, pop, args, fail, _, hblk, hins, hcb⟩ :=
        classify_int_value_ne_no hcl (by intro h; cases h)
      have hbad := (hno.2 blk (List.mem_of_getElem? hblk) _ (List.mem_of_getElem? hins) dsts pop args fail rfl).2
      cases Result.ok_injective (hcb.symm.trans hbad)
    · intro heq
      subst heq
      obtain ⟨_, hcls⟩ := classify_int_value_ne_no hcl (by intro h; cases h)
      rcases hcls with ⟨pos, hdef0, hif⟩ | ⟨b, idx, blk, dsts, pop, args, fail, _, hblk, hins, hlf, _⟩
      · have hv32 : (UScalar.cast .U32 vu : ssa.ValId).val = v := by
          rw [UScalar.cast_val_eq, hvuVal]
          have hpow : 2 ^ UScalarTy.U32.numBits = 2 ^ 32 := rfl
          exact Nat.mod_eq_of_lt (by omega)
        have hdef0' : edit.analysis.defs.val[(UScalar.cast .U32 vu : ssa.ValId).val]? =
            some (.Param 0#u32 pos) := by
          rw [hv32, ← hvuVal]; exact hdef0
        have horig := FullPassSound.Dce.production_definition_origin huniq hdefInB
          edit.analysis.definitionSites hdef0' (by simp)
        obtain ⟨row, block, hrowBlk, hcase⟩ := horig
        rcases hcase with ⟨index, hparamAt, hsiteEq⟩ | ⟨_, _, _, _, hsiteEq⟩
        · injection hsiteEq with hrow0 _
          have hr0 : row = 0 := by
            have hrb := hpwf.blocksBound _ edit.analysis.originalAt
            have hlt := (List.getElem?_eq_some_iff.mp hrowBlk).1
            have h1 : (0#u32 : U32).val = (BitVec.ofNat 32 row).toNat := congrArg UScalar.val hrow0
            simp only [UScalar.ofNatCore_val_eq, BitVec.toNat_ofNat] at h1
            omega
          subst hr0
          have hmem : (UScalar.cast .U32 vu : ssa.ValId) ∈ block.params.val :=
            List.mem_of_getElem? hparamAt
          have hfalse := hno.1 block (UScalar.cast .U32 vu) hrowBlk hmem
          cases Result.ok_injective (hif.symm.trans hfalse)
        · cases hsiteEq
      · have hfalse := (hno.2 blk (List.mem_of_getElem? hblk) _ (List.mem_of_getElem? hins) dsts pop args fail rfl).1
        cases Result.ok_injective (hlf.symm.trans hfalse)
    · intro l r heq
      subst heq
      obtain ⟨_, b, idx, blk, dsts, pop, args, fail, _, hblk, hins, hcb⟩ :=
        classify_int_value_ne_no hcl (by intro h; cases h)
      have hbad := (hno.2 blk (List.mem_of_getElem? hblk) _ (List.mem_of_getElem? hins) dsts pop args fail rfl).2
      cases Result.ok_injective (hcb.symm.trans hbad)
    · intro l r heq
      subst heq
      obtain ⟨_, b, idx, blk, dsts, pop, args, fail, _, hblk, hins, hcb⟩ :=
        classify_int_value_ne_no hcl (by intro h; cases h)
      have hbad := (hno.2 blk (List.mem_of_getElem? hblk) _ (List.mem_of_getElem? hins) dsts pop args fail rfl).2
      cases Result.ok_injective (hcb.symm.trans hbad)
  have hneFixEq : ∀ {k : opt.unbox.Kind}, k ≠ .Fix →
      opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq k opt.unbox.Kind.Fix = ok false := by
    intro k hne
    cases k <;> simp [opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq,
      opt.unbox.Kind.read_discriminant] at hne ⊢
  have hanyFix : edit.anyFix = false := by
    have hrun := edit.scanFix
    unfold opt.unbox.unbox_ints_loop4 at hrun
    refine loop_partial _ (fun (_, _, af) => af = false) (fun (_, af) => af = false) ?_ _ rfl _ hrun
    rintro ⟨v, uf, af⟩ haf
    subst haf
    constructor
    · intro res hstop
      simp only [opt.unbox.unbox_ints_loop4.body] at hstop
      split at hstop
      · obtain ⟨b, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
        cases b
        · simp [bind_eq_ok] at hstop
        · simp only [↓reduceIte] at hstop
          obtain ⟨k, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
          cases k with
          | Param =>
            obtain ⟨ds, _, hstop⟩ := (bind_eq_ok _ _ _).mp hstop
            cases ds <;> simp [bind_eq_ok] at hstop
          | _ => simp [bind_eq_ok] at hstop
      · cases Result.ok_injective hstop; rfl
    · rintro ⟨v', uf', af'⟩ hstep
      simp only [opt.unbox.unbox_ints_loop4.body] at hstep
      split at hstep
      · obtain ⟨b, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hstep
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          cases Result.ok_injective hstep; rfl
        · simp only [↓reduceIte] at hstep
          obtain ⟨k, hk, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          have hkNot := hnoKinds v.val k (Specret.read_row hk)
          cases k with
          | No | Box _ | Const _ =>
            obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
            cases Result.ok_injective hstep; rfl
          | Fix => exact absurd rfl hkNot.2.2.1
          | BitBin op l r => exact absurd rfl (hkNot.1 op l r)
          | BitUn op x => exact absurd rfl (hkNot.2.1 op x)
          | Div l r => exact absurd rfl (hkNot.2.2.2.1 l r)
          | Rem l r => exact absurd rfl (hkNot.2.2.2.2 l r)
          | Arith _ l r =>
            simp only [lift, bind_ok] at hstep
            obtain ⟨k1, hk1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
            have hne1 := hneFixEq (hnoKinds _ k1 (Specret.read_row hk1)).2.2.1
            rw [hne1, bind_ok] at hstep
            simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hstep
            obtain ⟨k2, hk2, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
            have hne2 := hneFixEq (hnoKinds _ k2 (Specret.read_row hk2)).2.2.1
            rw [hne2, bind_ok] at hstep
            simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hstep
            obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
            cases Result.ok_injective hstep; rfl
          | Param =>
            obtain ⟨ds, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
            cases ds with
            | Undef | Instr _ _ | Multi =>
              obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
              cases Result.ok_injective hstep; rfl
            | Param blk idx =>
              simp only [lift, bind_ok] at hstep
              obtain ⟨es, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
              obtain ⟨⟨uf1, af1⟩, hinner, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
              obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
              cases Result.ok_injective hstep
              unfold opt.unbox.unbox_ints_loop4_loop0 at hinner
              refine loop_partial _ (fun (_, afi, _) => afi = false) (fun (_, afi) => afi = false) ?_ _ rfl _ hinner
              rintro ⟨ufi, afi, ei⟩ hafi
              subst hafi
              constructor
              · intro out hst
                simp only [opt.unbox.unbox_ints_loop4_loop0.body] at hst
                split at hst
                · simp [bind_eq_ok] at hst
                · cases Result.ok_injective hst; rfl
              · rintro ⟨ufi', afi', ei'⟩ hst
                simp only [opt.unbox.unbox_ints_loop4_loop0.body] at hst
                split at hst
                · obtain ⟨_, _, hst⟩ := (bind_eq_ok _ _ _).mp hst
                  obtain ⟨⟨_, _⟩, _, hst⟩ := (bind_eq_ok _ _ _).mp hst
                  simp only [lift, bind_ok] at hst
                  obtain ⟨oa, _, hst⟩ := (bind_eq_ok _ _ _).mp hst
                  obtain ⟨⟨uf1, af1⟩, hmatch, hst⟩ := (bind_eq_ok _ _ _).mp hst
                  obtain ⟨_, _, hst⟩ := (bind_eq_ok _ _ _).mp hst
                  cases Result.ok_injective hst
                  cases oa with
                  | none =>
                    exact (Prod.mk.inj (Result.ok_injective hmatch)).2.symm
                  | some a =>
                    obtain ⟨ka, hka, hmatch⟩ := (bind_eq_ok _ _ _).mp hmatch
                    have hnea := hneFixEq (hnoKinds _ ka (Specret.read_row hka)).2.2.1
                    rw [hnea, bind_ok] at hmatch
                    simp only [Bool.false_eq_true, ↓reduceIte] at hmatch
                    exact (Prod.mk.inj (Result.ok_injective hmatch)).2.symm
                · cases Result.ok_injective hst
      · cases Result.ok_injective hstep
  have hpruned : edit.prunedLive = edit.analysis.live := by
    have hrun := edit.pruneFix
    unfold opt.unbox.unbox_ints_loop5 at hrun
    refine loop_partial _ (fun (cu, _) => cu = edit.analysis.live) (fun cu => cu = edit.analysis.live) ?_ _ rfl _ hrun
    rintro ⟨cu, v⟩ hcu
    subst hcu
    constructor
    · intro out hstop
      simp only [opt.unbox.unbox_ints_loop5.body] at hstop
      split at hstop
      · simp [bind_eq_ok] at hstop
      · cases Result.ok_injective hstop; rfl
    · rintro ⟨cu', v'⟩ hstep
      simp only [opt.unbox.unbox_ints_loop5.body] at hstep
      split at hstep
      · obtain ⟨b, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨cu1, hcu1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        cases Result.ok_injective hstep
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hcu1
          exact (Result.ok_injective hcu1).symm
        · simp only [↓reduceIte] at hcu1
          obtain ⟨k, hk, hcu1⟩ := (bind_eq_ok _ _ _).mp hcu1
          have hne := hneFixEq (hnoKinds v.val k (Specret.read_row hk)).2.2.1
          rw [hne, bind_ok] at hcu1
          simp only [Bool.false_eq_true, ↓reduceIte] at hcu1
          exact (Result.ok_injective hcu1).symm
      · cases Result.ok_injective hstep
  have hpre : edit.preRewriteBlocks = edit.grown.blocks := by
    have hprep := edit.prepBlocks
    rw [hanyFix] at hprep
    simp only [Bool.false_eq_true, ↓reduceIte] at hprep
    exact (Prod.mk.inj (Result.ok_injective hprep)).1.symm
  exact ⟨hanyFix, hpruned, hpre, hnoKinds⟩

/-! ### 4. `unbox_ints_loop6`: shadow allocation invariants -/

theorem int_shadows_invariants {p q : ssa.SsaProgram} {fi : Usize}
    {facts updated : opt.facts.Facts} {count : U32}
    (edit : IntRewrite p q fi facts updated count)
    (hpruned : edit.prunedLive = edit.analysis.live)
    (hvtBound : edit.analysis.original.val_types.val.length < 2 ^ 31) :
    edit.shadow.val.length = edit.analysis.original.val_types.val.length ∧
    edit.functions.val.length = p.functions.val.length ∧
    (∀ i, i ≠ fi.val → edit.functions.val[i]? = p.functions.val[i]?) ∧
    edit.grown.val_types.val.length ≥ edit.analysis.original.val_types.val.length ∧
    (∀ v, v < edit.analysis.original.val_types.val.length →
      edit.grown.val_types.val[v]? = edit.analysis.original.val_types.val[v]?) ∧
    (∀ (v : ssa.ValId) (k : opt.unbox.Kind),
      v.val < edit.analysis.original.val_types.val.length →
      Known edit.analysis.live v →
      edit.analysis.kinds.val[v.val]? = some k →
      ∃ raw, edit.shadow.val[v.val]? = some raw ∧
        match k with
        | .Box r => raw = r
        | _ => edit.analysis.original.val_types.val.length ≤ raw.val ∧
               raw.val < edit.grown.val_types.val.length ∧
               edit.grown.val_types.val[raw.val]? = some .I64) ∧
    (∀ (v1 v2 : ssa.ValId) (k1 k2 : opt.unbox.Kind) (r1 r2 : ssa.ValId),
      v1.val < edit.analysis.original.val_types.val.length →
      v2.val < edit.analysis.original.val_types.val.length →
      Known edit.analysis.live v1 → Known edit.analysis.live v2 →
      edit.analysis.kinds.val[v1.val]? = some k1 →
      edit.analysis.kinds.val[v2.val]? = some k2 →
      (∀ x, k1 ≠ .Box x) → (∀ x, k2 ≠ .Box x) →
      edit.shadow.val[v1.val]? = some r1 →
      edit.shadow.val[v2.val]? = some r2 →
      r1 = r2 → v1 = v2) ∧
    edit.grown = { edit.analysis.original with val_types := edit.grown.val_types } := by
  have hseedLen : edit.initialShadow.val.length = edit.analysis.original.val_types.val.length := by
    obtain ⟨out, hspec, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
      (alloc.vec.Vec.resize_spec ssa.ValId.Insts.CoreCloneClone (alloc.vec.Vec.new ssa.ValId)
        edit.analysis.original.val_types.len core.num.U32.MAX (by rfl))
    cases Result.ok_injective (hspec.symm.trans edit.allocateShadow)
    simp [hval, alloc.vec.Vec.new]
  have hsh := allocate_shadows (hpruned ▸ edit.shadows)
  let nv0 := edit.analysis.original.val_types.val.length
  suffices h : ∀ (n : Nat) (fns : Functions) (fx : opt.facts.Facts) (tbl : Values),
      Shadows fi edit.analysis.kinds edit.analysis.live p.functions facts edit.initialShadow
        n fns fx tbl →
      n ≤ nv0 →
      tbl.val.length = nv0 ∧
      fns.val.length = p.functions.val.length ∧
      (∀ i, i ≠ fi.val → fns.val[i]? = p.functions.val[i]?) ∧
      ∃ cur, fns.val[fi.val]? = some cur ∧
        cur = { edit.analysis.original with val_types := cur.val_types } ∧
        cur.val_types.val.length ≥ nv0 ∧
        cur.val_types.val.length ≤ nv0 + n ∧
        (∀ v, v < nv0 → cur.val_types.val[v]? = edit.analysis.original.val_types.val[v]?) ∧
        (∀ (v : ssa.ValId) (k : opt.unbox.Kind),
          v.val < n → Known edit.analysis.live v → edit.analysis.kinds.val[v.val]? = some k →
          ∃ raw, tbl.val[v.val]? = some raw ∧
            match k with
            | .Box r => raw = r
            | _ => nv0 ≤ raw.val ∧ raw.val < cur.val_types.val.length ∧
                   cur.val_types.val[raw.val]? = some .I64) ∧
        (∀ (v1 v2 : ssa.ValId) (k1 k2 : opt.unbox.Kind) (r1 r2 : ssa.ValId),
          v1.val < n → v2.val < n →
          Known edit.analysis.live v1 → Known edit.analysis.live v2 →
          edit.analysis.kinds.val[v1.val]? = some k1 →
          edit.analysis.kinds.val[v2.val]? = some k2 →
          (∀ x, k1 ≠ .Box x) → (∀ x, k2 ≠ .Box x) →
          tbl.val[v1.val]? = some r1 → tbl.val[v2.val]? = some r2 →
          r1 = r2 → v1 = v2) by
    obtain ⟨h1, h2, h3, cur, hcurAt, hcurEq, hge, _, hpref, hraw, hinj⟩ :=
      h nv0 edit.functions updated edit.shadow hsh (Nat.le_refl _)
    cases Option.some.inj (hcurAt.symm.trans edit.grownAt)
    exact ⟨h1, h2, h3, hge, hpref, hraw, hinj, hcurEq⟩
  intro n fns fx tbl hsteps hnle
  induction hsteps with
  | initial =>
    exact ⟨hseedLen, rfl, fun _ _ => rfl, edit.analysis.original, edit.analysis.originalAt,
      rfl, Nat.le_refl _, by omega, fun _ _ => rfl,
      fun _ _ hlt => by omega, fun _ _ _ _ _ _ hlt => by omega⟩
  | @advance i before f' g tbl' upd' sh' hprev hentry ih =>
    obtain ⟨h1, h2, h3, cur, hcurAt, hcurEq, hge, hle, hpref, hraw, hinj⟩ := ih (by omega)
    cases hentry with
    | skip hnot =>
      refine ⟨h1, h2, h3, cur, hcurAt, hcurEq, hge, by omega, hpref, ?_, ?_⟩
      · intro v k hv hkv hkd
        by_cases hvi : v.val = i.val
        · have heq : UScalar.cast .Usize v = i := UScalar.eq_of_val_eq (by rw [cast_usize]; exact hvi)
          unfold Known at hkv; rw [heq, hnot] at hkv; cases Result.ok_injective hkv
        · exact hraw v k (by omega) hkv hkd
      · intro v1 v2 k1 k2 r1 r2 hv1 hv2 hk1 hk2 hkd1 hkd2 hnb1 hnb2 hr1 hr2 hreq
        have hv1' : v1.val < i.val := by
          by_contra hc; have hvi : v1.val = i.val := by omega
          have heq : UScalar.cast .Usize v1 = i := UScalar.eq_of_val_eq (by rw [cast_usize]; exact hvi)
          unfold Known at hk1; rw [heq, hnot] at hk1; cases Result.ok_injective hk1
        have hv2' : v2.val < i.val := by
          by_contra hc; have hvi : v2.val = i.val := by omega
          have heq : UScalar.cast .Usize v2 = i := UScalar.eq_of_val_eq (by rw [cast_usize]; exact hvi)
          unfold Known at hk2; rw [heq, hnot] at hk2; cases Result.ok_injective hk2
        exact hinj v1 v2 k1 k2 r1 r2 hv1' hv2' hk1 hk2 hkd1 hkd2 hnb1 hnb2 hr1 hr2 hreq
    | use hmem hkind hsrc hset hget =>
      rename_i kind raw
      have hshLen : sh'.val.length = nv0 := by rw [hset, List.length_set, h1]
      cases hsrc with
      | reuse hkBox =>
        refine ⟨hshLen, h2, h3, cur, hcurAt, hcurEq, hge, by omega, hpref, ?_, ?_⟩
        · intro v k hv hkv hkd
          by_cases hvi : v.val = i.val
          · rw [hvi] at hkd
            cases Option.some.inj (hkind.symm.trans hkd)
            refine ⟨raw, by rw [hvi]; exact hget, ?_⟩
            rw [hkBox]
          · obtain ⟨r', hr', hprop⟩ := hraw v k (by omega) hkv hkd
            refine ⟨r', ?_, hprop⟩
            rw [hset, List.getElem?_set_ne (Ne.symm hvi), hr']
        · intro v1 v2 k1 k2 r1 r2 hv1 hv2 hk1 hk2 hkd1 hkd2 hnb1 hnb2 hr1 hr2 hreq
          have hv1' : v1.val < i.val := by
            by_contra hc; have hvi : v1.val = i.val := by omega
            rw [hvi] at hkd1; cases Option.some.inj (hkind.symm.trans hkd1)
            exact hnb1 raw hkBox
          have hv2' : v2.val < i.val := by
            by_contra hc; have hvi : v2.val = i.val := by omega
            rw [hvi] at hkd2; cases Option.some.inj (hkind.symm.trans hkd2)
            exact hnb2 raw hkBox
          rw [hset, List.getElem?_set_ne (by omega)] at hr1
          rw [hset, List.getElem?_set_ne (by omega)] at hr2
          exact hinj v1 v2 k1 k2 r1 r2 hv1' hv2' hk1 hk2 hkd1 hkd2 hnb1 hnb2 hr1 hr2 hreq
      | allocate hnotBox horigAt hfact halloc hgSet =>
        rename_i _ grown' _
        cases Option.some.inj (hcurAt.symm.trans horigAt)
        obtain ⟨hrawEq, hvtApp, hgrownEq⟩ := allocate_integer halloc
        have hrawVal : raw.val = cur.val_types.val.length := by
          rw [hrawEq, UScalar.cast_val_eq]
          have hpow : 2 ^ UScalarTy.U32.numBits = 2 ^ 32 := rfl
          have hclen : cur.val_types.len.val = cur.val_types.val.length := rfl
          exact Nat.mod_eq_of_lt (by omega)
        have hgrownAt' : g.val[fi.val]? = some grown' := by
          rw [hgSet, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hcurAt).1]
        have hgrownShape : grown' = { edit.analysis.original with val_types := grown'.val_types } := by
          rw [hgrownEq, hcurEq]
        have hvtLen' : grown'.val_types.val.length = cur.val_types.val.length + 1 := by
          rw [hvtApp, List.length_append, List.length_singleton]
        have hvtAtRaw : grown'.val_types.val[raw.val]? = some .I64 := by
          rw [hvtApp, hrawVal, List.getElem?_append_right (Nat.le_refl _)]
          simp
        refine ⟨hshLen, by rw [hgSet, List.length_set, h2],
          fun j hj => by rw [hgSet, List.getElem?_set_ne (Ne.symm hj), h3 j hj],
          grown', hgrownAt', hgrownShape, by omega, by omega, ?_, ?_, ?_⟩
        · intro v hv
          rw [hvtApp, List.getElem?_append_left (by omega), hpref v hv]
        · intro v k hv hkv hkd
          by_cases hvi : v.val = i.val
          · rw [hvi] at hkd
            cases Option.some.inj (hkind.symm.trans hkd)
            refine ⟨raw, by rw [hvi]; exact hget, ?_⟩
            cases kind with
            | Box x => exact absurd rfl (hnotBox x)
            | No | Const _ | Arith _ _ _ | Div _ _ | Rem _ _ | BitBin _ _ _ | BitUn _ _ | Param | Fix => exact ⟨by omega, by omega, hvtAtRaw⟩
          · obtain ⟨r', hr', hprop⟩ := hraw v k (by omega) hkv hkd
            refine ⟨r', by rw [hset, List.getElem?_set_ne (Ne.symm hvi), hr'], ?_⟩
            cases k with
            | Box x => exact hprop
            | No | Const _ | Arith _ _ _ | Div _ _ | Rem _ _ | BitBin _ _ _ | BitUn _ _ | Param | Fix =>
              obtain ⟨hgeR, hltR, hvtR⟩ := hprop
              exact ⟨hgeR, by omega, by rw [hvtApp, List.getElem?_append_left hltR, hvtR]⟩
        · intro v1 v2 k1 k2 r1 r2 hv1 hv2 hk1 hk2 hkd1 hkd2 hnb1 hnb2 hr1 hr2 hreq
          by_cases hv1i : v1.val = i.val
          · by_cases hv2i : v2.val = i.val
            · exact UScalar.eq_of_val_eq (by omega)
            · rw [hv1i, hget] at hr1; cases Option.some.inj hr1
              rw [hset, List.getElem?_set_ne (Ne.symm hv2i)] at hr2
              obtain ⟨r2', hr2', hprop2⟩ := hraw v2 k2 (by omega) hk2 hkd2
              cases Option.some.inj (hr2.symm.trans hr2')
              have hlt2 : r2.val < cur.val_types.val.length := by
                cases k2 with
                | Box x => exact absurd rfl (hnb2 x)
                | No | Const _ | Arith _ _ _ | Div _ _ | Rem _ _ | BitBin _ _ _ | BitUn _ _ | Param | Fix => exact hprop2.2.1
              rw [← hreq, hrawVal] at hlt2; omega
          · by_cases hv2i : v2.val = i.val
            · rw [hv2i, hget] at hr2; cases Option.some.inj hr2
              rw [hset, List.getElem?_set_ne (Ne.symm hv1i)] at hr1
              obtain ⟨r1', hr1', hprop1⟩ := hraw v1 k1 (by omega) hk1 hkd1
              cases Option.some.inj (hr1.symm.trans hr1')
              have hlt1 : r1.val < cur.val_types.val.length := by
                cases k1 with
                | Box x => exact absurd rfl (hnb1 x)
                | No | Const _ | Arith _ _ _ | Div _ _ | Rem _ _ | BitBin _ _ _ | BitUn _ _ | Param | Fix => exact hprop1.2.1
              rw [hreq, hrawVal] at hlt1; omega
            · rw [hset, List.getElem?_set_ne (Ne.symm hv1i)] at hr1
              rw [hset, List.getElem?_set_ne (Ne.symm hv2i)] at hr2
              exact hinj v1 v2 k1 k2 r1 r2 (by omega) (by omega) hk1 hk2 hkd1 hkd2 hnb1 hnb2 hr1 hr2 hreq

/-! ### 5. `unbox_ints_loop5`: per-block param boxing & 1->1 / 1->2 instruction mapping -/

/-- One old instruction's emission in `unbox_ints_loop5_loop1`. -/
inductive IntInstrEmit (nv0 : Nat) (kinds : Kinds) (live : opt.util.BitSet) (shadow : Values) :
    ssa.SsaInstr → List ssa.SsaInstr → Prop where
  | constEmit {dst raw : ssa.ValId} {c : I64} :
      dst.val < nv0 → Known live dst →
      kinds.val[dst.val]? = some (.Const c) →
      shadow.val[dst.val]? = some raw →
      IntInstrEmit nv0 kinds live shadow (.ConstSmall dst c) [.ConstSmall dst c, .ConstSmall raw c]
  | arithEmit {op : U8} {dst l r raw sl sr : ssa.ValId} :
      dst.val < nv0 → Known live dst →
      kinds.val[dst.val]? = some (.Arith op l r) →
      shadow.val[dst.val]? = some raw →
      shadow.val[l.val]? = some sl →
      shadow.val[r.val]? = some sr →
      IntInstrEmit nv0 kinds live shadow (arithmeticRow op dst l r)
        [arithmeticRow op raw sl sr, .BoxI64 dst raw]
  | keep (ins : ssa.SsaInstr) :
      (∀ defs, opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok defs →
        defs.val.length = 1 →
        ∀ dst, defs.val[0]? = some dst → dst.val < nv0 → Known live dst →
          ∀ k, kinds.val[dst.val]? = some k →
            (∀ c, k ≠ .Const c) ∧ (∀ op l r, k ≠ .Arith op l r)) →
      IntInstrEmit nv0 kinds live shadow ins [ins]

/-- Per-block parameter unboxing relation for `unbox_ints_loop5_loop0`. -/
inductive IntParamEmit (nv0 : Nat) (kinds : Kinds) (live : opt.util.BitSet) (shadow : Values) :
    List ssa.ValId → List ssa.ValId → List ssa.SsaInstr → Prop where
  | nil : IntParamEmit nv0 kinds live shadow [] [] []
  | keep {ps newPs boxes} {p : ssa.ValId} :
      IntParamEmit nv0 kinds live shadow ps newPs boxes →
      (p.val < nv0 → Known live p → kinds.val[p.val]? ≠ some .Param) →
      IntParamEmit nv0 kinds live shadow (ps ++ [p]) (newPs ++ [p]) boxes
  | unbox {ps newPs boxes} {p raw : ssa.ValId} :
      IntParamEmit nv0 kinds live shadow ps newPs boxes →
      p.val < nv0 → Known live p → kinds.val[p.val]? = some .Param →
      shadow.val[p.val]? = some raw →
      IntParamEmit nv0 kinds live shadow (ps ++ [p]) (newPs ++ [raw]) (boxes ++ [.BoxI64 p raw])

theorem IntParamEmit.length_eq {nv0 : Nat} {kinds : Kinds} {live : opt.util.BitSet} {shadow : Values}
    {ps newPs : List ssa.ValId} {boxes : List ssa.SsaInstr}
    (h : IntParamEmit nv0 kinds live shadow ps newPs boxes) :
    newPs.length = ps.length := by
  induction h with
  | nil => rfl
  | keep _ _ ih => simp [ih]
  | unbox _ _ _ _ _ ih => simp [ih]

theorem IntParamEmit.entry_unchanged {nv0 : Nat} {kinds : Kinds} {live : opt.util.BitSet} {shadow : Values}
    {ps newPs : List ssa.ValId} {boxes : List ssa.SsaInstr}
    (h : IntParamEmit nv0 kinds live shadow ps newPs boxes)
    (hno : ∀ p ∈ ps, p.val < nv0 → Known live p → kinds.val[p.val]? ≠ some .Param) :
    newPs = ps ∧ boxes = [] := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | keep _ _ ih =>
    obtain ⟨h1, h2⟩ := ih (fun q hq => hno q (List.mem_append_left _ hq))
    exact ⟨by rw [h1], h2⟩
  | @unbox ps' _ _ p raw _ hlt hkn hkp _ _ =>
    exact absurd hkp (hno p (List.mem_append_right _ List.mem_cons_self) hlt hkn)

theorem IntParamEmit.getElem_iff {nv0 : Nat} {kinds : Kinds} {live : opt.util.BitSet} {shadow : Values}
    {ps newPs : List ssa.ValId} {boxes : List ssa.SsaInstr}
    (h : IntParamEmit nv0 kinds live shadow ps newPs boxes) {k : Nat} {p : ssa.ValId}
    (hp : ps[k]? = some p) :
    (p.val < nv0 ∧ Known live p ∧ kinds.val[p.val]? = some .Param ∧
      ∃ raw, shadow.val[p.val]? = some raw ∧ newPs[k]? = some raw ∧ .BoxI64 p raw ∈ boxes) ∨
    ((p.val < nv0 → Known live p → kinds.val[p.val]? ≠ some .Param) ∧ newPs[k]? = some p) := by
  induction h with
  | nil => simp at hp
  | @keep ps' newPs' boxes' q hprev hnot ih =>
    have hlen := hprev.length_eq
    by_cases hk : k < ps'.length
    · rw [List.getElem?_append_left hk] at hp
      rw [List.getElem?_append_left (by omega)]
      exact ih hp
    · have hkeq : k = ps'.length := by
        have hlt := (List.getElem?_eq_some_iff.mp hp).1; simp at hlt; omega
      subst hkeq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hp; simp at hp; subst hp
      right; exact ⟨hnot, by rw [List.getElem?_append_right (by omega)]; simp [hlen]⟩
  | @unbox ps' newPs' boxes' q raw hprev hlt hkn hkp hsh ih =>
    have hlen := hprev.length_eq
    by_cases hk : k < ps'.length
    · rw [List.getElem?_append_left hk] at hp
      rw [List.getElem?_append_left (by omega)]
      rcases ih hp with ⟨a, b, c, r, hr, hnp, hmem⟩ | h2
      · left; exact ⟨a, b, c, r, hr, hnp, List.mem_append_left _ hmem⟩
      · right; exact h2
    · have hkeq : k = ps'.length := by
        have hlt' := (List.getElem?_eq_some_iff.mp hp).1; simp at hlt'; omega
      subst hkeq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hp; simp at hp; subst hp
      left
      exact ⟨hlt, hkn, hkp, raw, hsh,
        by rw [List.getElem?_append_right (by omega)]; simp [hlen],
        List.mem_append_right _ List.mem_cons_self⟩

theorem IntParamEmit.boxes_origin {nv0 : Nat} {kinds : Kinds} {live : opt.util.BitSet} {shadow : Values}
    {ps newPs : List ssa.ValId} {boxes : List ssa.SsaInstr}
    (h : IntParamEmit nv0 kinds live shadow ps newPs boxes)
    {ins : ssa.SsaInstr} (hmem : ins ∈ boxes) :
    ∃ p raw, ins = .BoxI64 p raw ∧ p ∈ ps ∧ p.val < nv0 ∧ Known live p ∧
      kinds.val[p.val]? = some .Param ∧ shadow.val[p.val]? = some raw := by
  induction h with
  | nil => simp at hmem
  | keep _ _ ih =>
    obtain ⟨p, raw, rfl, hp, hlt, hkn, hkp, hsh⟩ := ih hmem
    exact ⟨p, raw, rfl, List.mem_append_left _ hp, hlt, hkn, hkp, hsh⟩
  | unbox _ hlt hkn hkp hsh ih =>
    rcases List.mem_append.mp hmem with h1 | h2
    · obtain ⟨p, raw, rfl, hp, h1, h2, h3, h4⟩ := ih h1
      exact ⟨p, raw, rfl, List.mem_append_left _ hp, h1, h2, h3, h4⟩
    · simp only [List.mem_singleton] at h2
      exact ⟨_, _, h2, List.mem_append_right _ List.mem_cons_self, hlt, hkn, hkp, hsh⟩

theorem IntParamEmit.boxes_nodup_params {nv0 : Nat} {kinds : Kinds} {live : opt.util.BitSet}
    {shadow : Values} {ps newPs : List ssa.ValId} {boxes : List ssa.SsaInstr}
    (h : IntParamEmit nv0 kinds live shadow ps newPs boxes) (hnodup : ps.Nodup) :
    ∀ (i j : Nat) (p1 r1 p2 r2 : ssa.ValId),
      boxes[i]? = some (.BoxI64 p1 r1) → boxes[j]? = some (.BoxI64 p2 r2) → i ≠ j → p1 ≠ p2 := by
  induction h with
  | nil => intro _ _ _ _ _ _ h1; simp at h1
  | keep _ _ ih =>
    exact ih (List.nodup_append.mp hnodup).1
  | @unbox ps' newPs' boxes' q raw hprev _ _ _ _ ih =>
    have hnd := List.nodup_append.mp hnodup
    intro i j p1 r1 p2 r2 h1 h2 hne
    by_cases hi : i < boxes'.length
    · rw [List.getElem?_append_left hi] at h1
      by_cases hj : j < boxes'.length
      · rw [List.getElem?_append_left hj] at h2
        exact ih hnd.1 i j p1 r1 p2 r2 h1 h2 hne
      · have hjeq : j = boxes'.length := by
          have := (List.getElem?_eq_some_iff.mp h2).1; simp at this; omega
        subst hjeq; rw [List.getElem?_append_right (Nat.le_refl _)] at h2; simp at h2
        rcases h2 with ⟨rfl, rfl⟩
        obtain ⟨_, _, heq, hmem, _⟩ := hprev.boxes_origin (List.mem_of_getElem? h1)
        cases heq
        exact fun hpeq => hnd.2.2 _ hmem q List.mem_cons_self hpeq
    · have hieq : i = boxes'.length := by
        have := (List.getElem?_eq_some_iff.mp h1).1; simp at this; omega
      subst hieq; rw [List.getElem?_append_right (Nat.le_refl _)] at h1; simp at h1
      rcases h1 with ⟨rfl, rfl⟩
      have hj : j < boxes'.length := by
        have := (List.getElem?_eq_some_iff.mp h2).1; simp at this; omega
      rw [List.getElem?_append_left hj] at h2
      obtain ⟨_, _, heq, hmem, _⟩ := hprev.boxes_origin (List.mem_of_getElem? h2)
      cases heq
      exact fun hpeq => hnd.2.2 _ hmem q List.mem_cons_self hpeq.symm

/-- Exact per-block rewrite witness for `unbox_ints_loop5`. -/
structure IntBlockMap (nv0 : Nat) (kinds : Kinds) (live : opt.util.BitSet) (shadow : Values)
    (oldBlk newBlk : ssa.SsaBlock) where
  idEq : newBlk.id = oldBlk.id
  termEq : newBlk.term = oldBlk.term
  boxes : List ssa.SsaInstr
  paramEmit : IntParamEmit nv0 kinds live shadow oldBlk.params.val newBlk.params.val boxes
  chunks : List (List ssa.SsaInstr)
  chunksLen : chunks.length = oldBlk.instrs.val.length
  chunksEmit : ∀ (i : Nat) ins ch, oldBlk.instrs.val[i]? = some ins → chunks[i]? = some ch →
    IntInstrEmit nv0 kinds live shadow ins ch
  instrsEq : newBlk.instrs.val = boxes ++ chunks.flatten

private theorem loop7_loop0_spec {nv0 : Usize} {kinds : Kinds} {live : opt.util.BitSet}
    {shadow ps newp0 : Values} {unreach : U32} {out0 : Specret.Instructions} {n0 n1 : U32}
    {out1 : Specret.Instructions} {newp1 : Values}
    (hnoFix : ∀ (v : Nat) (k : opt.unbox.Kind), kinds.val[v]? = some k → k ≠ .Fix)
    (hnewp0 : newp0.val = []) (hout0 : out0.val = [])
    (hrun : opt.unbox.unbox_ints_loop7_loop0 nv0 kinds live shadow unreach n0 out0 ps newp0 0#usize =
      ok (n1, out1, newp1)) :
    IntParamEmit nv0.val kinds live shadow ps.val newp1.val out1.val := by
  unfold opt.unbox.unbox_ints_loop7_loop0 at hrun
  refine loop_partial _
    (fun (_, out, newp, q) => q.val ≤ ps.val.length ∧
      IntParamEmit nv0.val kinds live shadow (ps.val.take q.val) newp.val out.val)
    (fun (_, out, newp) => IntParamEmit nv0.val kinds live shadow ps.val newp.val out.val)
    ?_ _ ⟨Nat.zero_le _, by simp [hnewp0, hout0]; exact .nil⟩ _ hrun
  rintro ⟨n, out, newp, q⟩ ⟨hqle, hprev⟩
  constructor
  · intro res hstop
    simp only [opt.unbox.unbox_ints_loop7_loop0.body] at hstop
    split at hstop
    · simp [bind_eq_ok] at hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hq : q.val = ps.val.length := by scalar_tac
      simpa [hq] using hprev
  · rintro ⟨n', out', newp', q'⟩ hstep
    simp only [opt.unbox.unbox_ints_loop7_loop0.body] at hstep
    split at hstep
    · rename_i hlt
      obtain ⟨vi, hvi, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      simp only [lift, bind_ok] at hstep
      have hviAt := Specret.read_row hvi
      have htake : ps.val.take (q.val + 1) = ps.val.take q.val ++ [vi] := by
        rw [List.take_add_one, hviAt, Option.toList_some]
      obtain ⟨⟨n2, out2, newp2⟩, hbr, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨_, hinc, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      have hq' := add1_ok _ _ hinc
      have hltNat : q.val < ps.val.length := hlt
      refine ⟨by omega, ?_⟩
      rw [hq', htake]
      by_cases hltNv : (UScalar.cast .Usize vi : Usize) < nv0
      · rw [ite_eq_left hltNv] at hbr
        have hviLt : vi.val < nv0.val := by
          have : (UScalar.cast .Usize vi : Usize).val < nv0.val := hltNv
          rwa [cast_usize] at this
        obtain ⟨bLive, hbLive, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        cases bLive
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbr
          obtain ⟨_, hpush, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          obtain ⟨v2, hv2, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          rw [ite_eq_left hltNv] at hv2
          cases Result.ok_injective hv2
          cases Result.ok_injective hbr
          rw [push_ok _ _ _ hpush]
          exact .keep hprev (fun _ hkn => by
            unfold Known at hkn; rw [hbLive] at hkn; cases Result.ok_injective hkn)
        · simp only [↓reduceIte] at hbr
          obtain ⟨k, hk, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          obtain ⟨bParam, hbParam, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          have hkAt : kinds.val[vi.val]? = some k := by
            have := Specret.read_row hk; rwa [cast_usize] at this
          cases bParam
          · simp only [Bool.false_eq_true, ↓reduceIte] at hbr
            obtain ⟨_, hpush, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
            obtain ⟨v2, hv2, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
            rw [ite_eq_left hltNv] at hv2
            have hkNeFix : k ≠ .Fix := hnoFix vi.val k hkAt
            have hbFix : opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq k .Fix = ok false := by
              cases k <;> simp [opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq,
                opt.unbox.Kind.read_discriminant] at hkNeFix ⊢
            rw [hbFix, bind_ok] at hv2
            simp only [Bool.false_eq_true, ↓reduceIte] at hv2
            cases Result.ok_injective hv2
            cases Result.ok_injective hbr
            rw [push_ok _ _ _ hpush]
            have hkNe : k ≠ .Param := by
              cases k <;> simp [opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq,
                opt.unbox.Kind.read_discriminant] at hbParam ⊢
            exact .keep hprev (fun _ _ h => by rw [hkAt] at h; exact hkNe (Option.some.inj h))
          · simp only [↓reduceIte] at hbr
            obtain ⟨raw, hraw, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
            obtain ⟨_, hpushP, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
            obtain ⟨_, hpushI, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
            obtain ⟨_, _, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
            cases Result.ok_injective hbr
            have hkEq : k = .Param := by
              cases k <;> simp [opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq,
                opt.unbox.Kind.read_discriminant] at hbParam ⊢
            subst hkEq
            have hrawAt : shadow.val[vi.val]? = some raw := by
              have := Specret.read_row hraw; rwa [cast_usize] at this
            rw [push_ok _ _ _ hpushP, push_ok _ _ _ hpushI]
            exact .unbox hprev hviLt hbLive hkAt hrawAt
      · rw [ite_eq_right hltNv] at hbr
        obtain ⟨_, hpush, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        obtain ⟨v2, hv2, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        rw [ite_eq_right hltNv] at hv2
        cases Result.ok_injective hv2
        cases Result.ok_injective hbr
        rw [push_ok _ _ _ hpush]
        have hviGe : ¬ vi.val < nv0.val := by
          intro h; apply hltNv; change (UScalar.cast .Usize vi : Usize).val < nv0.val
          rwa [cast_usize]
        exact .keep hprev (fun h => absurd h hviGe)
    · cases Result.ok_injective hstep

private theorem loop7_loop1_spec {nv0 : Usize} {kinds : Kinds} {live : opt.util.BitSet}
    {shadow : Values} {unreach : U32} {old out0 out1 : Specret.Instructions} {n0 n1 : U32}
    (hnoBitOrFix : ∀ (v : Nat) (k : opt.unbox.Kind), kinds.val[v]? = some k →
      (∀ op l r, k ≠ .BitBin op l r) ∧ (∀ op x, k ≠ .BitUn op x) ∧ k ≠ .Fix ∧
      (∀ l r, k ≠ .Div l r) ∧ (∀ l r, k ≠ .Rem l r))
    (hconst_match : ∀ ins ∈ old.val, ∀ defs dst c,
      opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok defs →
      defs.val.length = 1 → defs.val[0]? = some dst →
      dst.val < nv0.val → Known live dst → kinds.val[dst.val]? = some (.Const c) →
      ins = .ConstSmall dst c)
    (harith_match : ∀ ins ∈ old.val, ∀ defs dst op l r,
      opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok defs →
      defs.val.length = 1 → defs.val[0]? = some dst →
      dst.val < nv0.val → Known live dst → kinds.val[dst.val]? = some (.Arith op l r) →
      ins = arithmeticRow op dst l r)
    (hrun : opt.unbox.unbox_ints_loop7_loop1 nv0 kinds live shadow unreach n0 old out0 0#usize =
      ok (n1, out1)) :
    ∃ chunks : List (List ssa.SsaInstr),
      chunks.length = old.val.length ∧
      (∀ (i : Nat) ins ch, old.val[i]? = some ins → chunks[i]? = some ch →
        IntInstrEmit nv0.val kinds live shadow ins ch) ∧
      out1.val = out0.val ++ chunks.flatten := by
  unfold opt.unbox.unbox_ints_loop7_loop1 at hrun
  refine loop_partial _
    (fun (_, out, i) => i.val ≤ old.val.length ∧
      ∃ chunks : List (List ssa.SsaInstr),
        chunks.length = i.val ∧
        (∀ (j : Nat) ins ch, j < i.val → old.val[j]? = some ins → chunks[j]? = some ch →
          IntInstrEmit nv0.val kinds live shadow ins ch) ∧
        out.val = out0.val ++ chunks.flatten)
    (fun (_, out) => ∃ chunks : List (List ssa.SsaInstr),
      chunks.length = old.val.length ∧
      (∀ (i : Nat) ins ch, old.val[i]? = some ins → chunks[i]? = some ch →
        IntInstrEmit nv0.val kinds live shadow ins ch) ∧
      out.val = out0.val ++ chunks.flatten)
    ?_ _ ⟨Nat.zero_le _, [], rfl, fun _ _ _ h => absurd h (Nat.not_lt_zero _), by simp⟩ _ hrun
  rintro ⟨n, out, i⟩ ⟨hile, chunks, hclen, hcemit, hout⟩
  constructor
  · intro res hstop
    simp only [opt.unbox.unbox_ints_loop7_loop1.body] at hstop
    split at hstop
    · simp [bind_eq_ok] at hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hi : i.val = old.val.length := by scalar_tac
      exact ⟨chunks, by omega, fun j ins ch h1 h2 =>
        hcemit j ins ch (by have := (List.getElem?_eq_some_iff.mp h1).1; omega) h1 h2, hout⟩
  · rintro ⟨n', out', i'⟩ hstep
    simp only [opt.unbox.unbox_ints_loop7_loop1.body] at hstep
    split at hstep
    · rename_i hlt
      obtain ⟨si, hsi, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨ds, hds, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨⟨n2, out2, handled⟩, hbr, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨out3, hout3, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨_, hinc, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      have hi' := add1_ok _ _ hinc
      have hltNat : i.val < old.val.length := hlt
      have hsiAt := Specret.read_row hsi
      suffices hch : ∃ ch : List ssa.SsaInstr,
          IntInstrEmit nv0.val kinds live shadow si ch ∧ out'.val = out.val ++ ch by
        obtain ⟨ch, hemit, hout3Eq⟩ := hch
        refine ⟨by omega, chunks ++ [ch], by simp [hclen, hi'], ?_, ?_⟩
        · intro j ins ch' hj h1 h2
          by_cases hji : j < i.val
          · rw [List.getElem?_append_left (by omega)] at h2
            exact hcemit j ins ch' hji h1 h2
          · have hjeq : j = i.val := by omega
            subst hjeq
            rw [List.getElem?_append_right (by omega)] at h2; simp [hclen] at h2; subst h2
            cases Option.some.inj (hsiAt.symm.trans h1)
            exact hemit
        · rw [hout3Eq, hout, List.flatten_append, List.flatten_singleton, List.append_assoc]
      have hkeep_branch : ∀ (hnot : ∀ defs, opt.ir.instr_defs si (alloc.vec.Vec.new ssa.ValId) = ok defs →
          defs.val.length = 1 → ∀ dst, defs.val[0]? = some dst → dst.val < nv0.val → Known live dst →
          ∀ k, kinds.val[dst.val]? = some k → (∀ c, k ≠ .Const c) ∧ (∀ op l r, k ≠ .Arith op l r)),
          handled = false → out2 = out →
          ∃ ch, IntInstrEmit nv0.val kinds live shadow si ch ∧ out'.val = out.val ++ ch := by
        intro hnot hhf ho2
        subst hhf; subst ho2
        simp only [Bool.false_eq_true, ↓reduceIte, MergeBlocks.clone_instr, bind_ok] at hout3
        exact ⟨[si], .keep si hnot, push_ok _ _ _ hout3⟩
      by_cases hlen1 : ds.len = 1#usize
      · rw [ite_eq_left hlen1] at hbr
        obtain ⟨vi, hvi, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        simp only [lift, bind_ok] at hbr
        have hviAt := Specret.read_row hvi
        have hdsLen : ds.val.length = 1 := congrArg UScalar.val hlen1
        by_cases hltNv : (UScalar.cast .Usize vi : Usize) < nv0
        · rw [ite_eq_left hltNv] at hbr
          have hviLt : vi.val < nv0.val := by
            have : (UScalar.cast .Usize vi : Usize).val < nv0.val := hltNv
            rwa [cast_usize] at this
          obtain ⟨bLive, hbLive, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
          cases bLive
          · simp only [Bool.false_eq_true, ↓reduceIte] at hbr
            obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbr)
            exact hkeep_branch (fun defs hdefs _ dst hdst _ hkn => by
              cases Result.ok_injective (hds.symm.trans hdefs)
              cases Option.some.inj (hviAt.symm.trans hdst)
              unfold Known at hkn; rw [hbLive] at hkn; cases Result.ok_injective hkn) rfl rfl
          · simp only [↓reduceIte] at hbr
            obtain ⟨k, hk, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
            have hkAt : kinds.val[vi.val]? = some k := by
              have := Specret.read_row hk; rwa [cast_usize] at this
            have hnotK := hnoBitOrFix vi.val k hkAt
            cases k with
            | BitBin op l r => exact absurd rfl (hnotK.1 op l r)
            | BitUn op x => exact absurd rfl (hnotK.2.1 op x)
            | Fix => exact absurd rfl hnotK.2.2.1
            | Div l r => exact absurd rfl (hnotK.2.2.2.1 l r)
            | Rem l r => exact absurd rfl (hnotK.2.2.2.2 l r)
            | No | Box _ | Param =>
              obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbr)
              exact hkeep_branch (fun defs hdefs _ dst hdst _ _ k' hk' => by
                cases Result.ok_injective (hds.symm.trans hdefs)
                cases Option.some.inj (hviAt.symm.trans hdst)
                cases Option.some.inj (hkAt.symm.trans hk')
                exact ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩) rfl rfl
            | Const c =>
              simp only [MergeBlocks.clone_instr, bind_ok] at hbr
              obtain ⟨outA, houtA, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
              obtain ⟨raw, hraw, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
              obtain ⟨outB, houtB, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
              obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbr)
              simp only [↓reduceIte] at hout3
              cases Result.ok_injective hout3
              have hrawAt : shadow.val[vi.val]? = some raw := by
                have := Specret.read_row hraw; rwa [cast_usize] at this
              have hsiEq := hconst_match si (List.mem_of_getElem? hsiAt) ds vi c hds hdsLen hviAt hviLt hbLive hkAt
              subst hsiEq
              refine ⟨[.ConstSmall vi c, .ConstSmall raw c],
                .constEmit hviLt hbLive hkAt hrawAt, ?_⟩
              rw [push_ok _ _ _ houtB, push_ok _ _ _ houtA, List.append_assoc]; rfl
            | Arith op l r =>
              obtain ⟨sl, hsl, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
              obtain ⟨sr, hsr, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
              obtain ⟨ni, hni, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
              obtain ⟨outA, houtA, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
              obtain ⟨raw, hraw, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
              obtain ⟨outB, houtB, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
              obtain ⟨_, _, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
              obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbr)
              simp only [↓reduceIte] at hout3
              cases Result.ok_injective hout3
              have hslAt : shadow.val[l.val]? = some sl := by
                have := Specret.read_row hsl; rwa [cast_usize] at this
              have hsrAt : shadow.val[r.val]? = some sr := by
                have := Specret.read_row hsr; rwa [cast_usize] at this
              have hrawAt : shadow.val[vi.val]? = some raw := by
                have := Specret.read_row hraw; rwa [cast_usize] at this
              have hniEq : ni = arithmeticRow op raw sl sr := by
                unfold arithmeticRow
                by_cases h0 : op = 0#u8
                · simp only [h0, ↓reduceIte] at hni ⊢
                  obtain ⟨raw', hraw', hni⟩ := (bind_eq_ok _ _ _).mp hni
                  cases Result.ok_injective (hraw.symm.trans hraw')
                  exact (Result.ok_injective hni).symm
                · simp only [h0, ↓reduceIte] at hni ⊢
                  by_cases h1 : op = 1#u8
                  · simp only [h1, ↓reduceIte] at hni ⊢
                    obtain ⟨raw', hraw', hni⟩ := (bind_eq_ok _ _ _).mp hni
                    cases Result.ok_injective (hraw.symm.trans hraw')
                    exact (Result.ok_injective hni).symm
                  · simp only [h1, ↓reduceIte] at hni ⊢
                    obtain ⟨raw', hraw', hni⟩ := (bind_eq_ok _ _ _).mp hni
                    cases Result.ok_injective (hraw.symm.trans hraw')
                    exact (Result.ok_injective hni).symm
              subst hniEq
              have hsiEq := harith_match si (List.mem_of_getElem? hsiAt) ds vi op l r hds hdsLen hviAt hviLt hbLive hkAt
              subst hsiEq
              refine ⟨[arithmeticRow op raw sl sr, .BoxI64 vi raw],
                .arithEmit hviLt hbLive hkAt hrawAt hslAt hsrAt, ?_⟩
              rw [push_ok _ _ _ houtB, push_ok _ _ _ houtA, List.append_assoc]; rfl
        · rw [ite_eq_right hltNv] at hbr
          obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbr)
          exact hkeep_branch (fun defs hdefs _ dst hdst hlt' => by
            cases Result.ok_injective (hds.symm.trans hdefs)
            cases Option.some.inj (hviAt.symm.trans hdst)
            exact absurd (show (UScalar.cast .Usize vi : Usize) < nv0 from by
              change (UScalar.cast .Usize vi : Usize).val < nv0.val; rwa [cast_usize]) hltNv) rfl rfl
      · rw [ite_eq_right hlen1] at hbr
        obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbr)
        exact hkeep_branch (fun defs hdefs hlen' => by
          cases Result.ok_injective (hds.symm.trans hdefs)
          exact absurd (UScalar.eq_of_val_eq (by simpa using hlen')) hlen1) rfl rfl
    · cases Result.ok_injective hstep

/-! ### 6. `unbox_ints_loop8` + `loop9`: exact mask characterization -/

theorem int_masks_invariants {p q : ssa.SsaProgram} {fi : Usize}
    {facts updated : opt.facts.Facts} {count : U32}
    (edit : IntRewrite p q fi facts updated count)
    (hpruned : edit.prunedLive = edit.analysis.live) :
    edit.masks.val.length = edit.grown.blocks.val.length ∧
    (∀ (b k : Nat), b < edit.masks.val.length →
      ((edit.masks.val[b]?.bind (fun m : alloc.vec.Vec Bool => m.val[k]?)) = some true ↔
        ∃ (v : Usize), v.val < edit.analysis.original.val_types.val.length ∧
          opt.util.BitSet.contains edit.analysis.live v = ok true ∧
          edit.analysis.kinds.val[v.val]? = some .Param ∧
          ∃ (bu ku : U32), bu.val = b ∧ ku.val = k ∧
            edit.analysis.defs.val[v.val]? = some (.Param bu ku))) := by
  -- Step 1: loop8 produces `initialMasks` of length `nb` with all entries `false`.
  have hinit : edit.initialMasks.val.length = edit.grown.blocks.val.length ∧
      ∀ (b k : Nat), edit.initialMasks.val[b]?.bind (fun m : alloc.vec.Vec Bool => m.val[k]?) ≠ some true := by
    have hrun := edit.allocateMasks
    unfold opt.unbox.unbox_ints_loop8 at hrun
    refine loop_partial _
      (fun (b, ms) => b.val ≤ edit.grown.blocks.val.length ∧ ms.val.length = b.val ∧
        ∀ (j k : Nat), ms.val[j]?.bind (fun m : alloc.vec.Vec Bool => m.val[k]?) ≠ some true)
      (fun ms => ms.val.length = edit.grown.blocks.val.length ∧
        ∀ (j k : Nat), ms.val[j]?.bind (fun m : alloc.vec.Vec Bool => m.val[k]?) ≠ some true)
      ?_ _ ⟨Nat.zero_le _, by simp [alloc.vec.Vec.with_capacity],
        fun j k => by simp [alloc.vec.Vec.with_capacity]⟩ _ hrun
    rintro ⟨b, ms⟩ ⟨hble, hlen, hallF⟩
    constructor
    · intro res hstop
      simp only [opt.unbox.unbox_ints_loop8.body] at hstop
      split at hstop
      · simp [bind_eq_ok] at hstop
      · rename_i hge
        cases Result.ok_injective hstop
        have hb : b.val = edit.grown.blocks.val.length := by scalar_tac
        exact ⟨by omega, hallF⟩
    · rintro ⟨b', ms'⟩ hstep
      simp only [opt.unbox.unbox_ints_loop8.body] at hstep
      split at hstep
      · rename_i hlt
        obtain ⟨elen, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨m, hm, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨_, hpush, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨_, hinc, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        cases Result.ok_injective hstep
        have hb' := add1_ok _ _ hinc
        have hltNat : b.val < edit.grown.blocks.val.length := hlt
        obtain ⟨m', hm', hmVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
          (alloc.vec.Vec.resize_spec core.clone.CloneBool (alloc.vec.Vec.new Bool) elen false (by rfl))
        cases Result.ok_injective (hm'.symm.trans hm)
        refine ⟨by omega, by rw [push_ok _ _ _ hpush, List.length_append, List.length_singleton, hlen, hb'], ?_⟩
        intro j k
        rw [push_ok _ _ _ hpush]
        by_cases hj : j < ms.val.length
        · rw [List.getElem?_append_left hj]; exact hallF j k
        · by_cases hjeq : j = ms.val.length
          · subst hjeq
            rw [List.getElem?_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem?_cons_zero, Option.bind_some, hmVal,
              alloc.vec.Vec.new, List.resize]
            by_cases hk : k < elen.val
            · simp [hk]
            · simp [hk]
          · have hgt : ms.val.length + 1 ≤ j := by omega
            rw [List.getElem?_eq_none (by simp; omega)]; simp
      · cases Result.ok_injective hstep
  -- Step 2: loop9 sets `masks[bu][ku] := true` iff `v < nv0 ∧ live[v] ∧ kinds[v] = .Param ∧ defs[v] = .Param bu ku`.
  have hrun := hpruned ▸ edit.markMasks
  unfold opt.unbox.unbox_ints_loop9 at hrun
  let P (n : Nat) (ms : Unbox.Masks) : Prop :=
    ms.val.length = edit.grown.blocks.val.length ∧
    ∀ (b k : Nat), b < ms.val.length →
      ((ms.val[b]?.bind (fun m : alloc.vec.Vec Bool => m.val[k]?)) = some true ↔
        ∃ (v : Usize), v.val < n ∧
          opt.util.BitSet.contains edit.analysis.live v = ok true ∧
          edit.analysis.kinds.val[v.val]? = some .Param ∧
          ∃ (bu ku : U32), bu.val = b ∧ ku.val = k ∧
            edit.analysis.defs.val[v.val]? = some (.Param bu ku))
  refine loop_partial _
    (fun (v, ms) => v.val ≤ edit.analysis.original.val_types.val.length ∧ P v.val ms)
    (fun ms => P edit.analysis.original.val_types.val.length ms)
    ?_ _ ⟨Nat.zero_le _, hinit.1, fun b k _ =>
      ⟨fun h => absurd h (hinit.2 b k), fun ⟨_, hlt, _⟩ => absurd hlt (Nat.not_lt_zero _)⟩⟩ _ hrun
  rintro ⟨v, ms⟩ ⟨hvle, hmsLen, hmsIff⟩
  constructor
  · intro res hstop
    simp only [opt.unbox.unbox_ints_loop9.body] at hstop
    split at hstop
    · simp [bind_eq_ok] at hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hv : v.val = edit.analysis.original.val_types.val.length := by scalar_tac
      exact ⟨hmsLen, fun b k hb => by simpa [hv] using hmsIff b k hb⟩
  · rintro ⟨v', ms'⟩ hstep
    simp only [opt.unbox.unbox_ints_loop9.body] at hstep
    split at hstep
    · rename_i hlt
      have hltNat : v.val < edit.analysis.original.val_types.val.length := hlt
      obtain ⟨bLive, hbLive, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨ms1, hms1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨_, hinc, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      have hv' := add1_ok _ _ hinc
      have hsame : ms' = ms →
          (opt.util.BitSet.contains edit.analysis.live v = ok true →
            edit.analysis.kinds.val[v.val]? = some .Param →
            ∀ bu ku, edit.analysis.defs.val[v.val]? ≠ some (.Param bu ku)) →
          v'.val ≤ edit.analysis.original.val_types.val.length ∧ P v'.val ms' := by
        intro hEq hnot
        subst hEq
        refine ⟨by omega, hmsLen, fun b k hb => ?_⟩
        rw [hmsIff b k hb]
        constructor
        · rintro ⟨u, hu, h1, h2, h3⟩; exact ⟨u, by omega, h1, h2, h3⟩
        · rintro ⟨u, hu, h1, h2, bu, ku, hbu, hku, hdef⟩
          by_cases huv : u.val = v.val
          · have hueq : u = v := UScalar.eq_of_val_eq huv
            subst hueq
            exact absurd hdef (hnot h1 h2 bu ku)
          · exact ⟨u, by omega, h1, h2, bu, ku, hbu, hku, hdef⟩
      cases bLive
      · simp only [Bool.false_eq_true, ↓reduceIte] at hms1
        exact hsame (Result.ok_injective hms1).symm (fun h => by rw [hbLive] at h; cases Result.ok_injective h)
      · simp only [↓reduceIte] at hms1
        obtain ⟨k, hk, hms2⟩ := (bind_eq_ok _ _ _).mp hms1
        obtain ⟨bParam, hbParam, hms3⟩ := (bind_eq_ok _ _ _).mp hms2
        have hkAt := Specret.read_row hk
        cases bParam
        · simp only [Bool.false_eq_true, ↓reduceIte] at hms3
          have hkNe : k ≠ .Param := by
            cases k <;> simp [opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq,
              opt.unbox.Kind.read_discriminant] at hbParam ⊢
          exact hsame (Result.ok_injective hms3).symm (fun _ hp => by
            rw [hkAt] at hp; exact absurd (Option.some.inj hp) hkNe)
        · simp only [↓reduceIte] at hms3
          have hkEq : k = .Param := by
            cases k <;> simp [opt.unbox.Kind.Insts.CoreCmpPartialEqKind.eq,
              opt.unbox.Kind.read_discriminant] at hbParam ⊢
          subst hkEq
          obtain ⟨ds, hds, hms4⟩ := (bind_eq_ok _ _ _).mp hms3
          have hdsAt := Specret.read_row hds
          cases ds with
          | Undef | Instr _ _ | Multi =>
            exact hsame (Result.ok_injective hms4).symm (fun _ _ bu ku h => by
              rw [hdsAt] at h; cases h)
          | Param blk idx =>
            simp only [lift, bind_ok] at hms4
            obtain ⟨⟨m, putM⟩, hmutM, hms4⟩ := (bind_eq_ok _ _ _).mp hms4
            obtain ⟨m1, hm1, hms4⟩ := (bind_eq_ok _ _ _).mp hms4
            obtain ⟨⟨_, putB⟩, hmutB, hms4⟩ := (bind_eq_ok _ _ _).mp hms4
            cases Result.ok_injective hms4
            obtain ⟨hmAt, rfl⟩ := Specret.open_row hmutM
            obtain ⟨hm1At, rfl⟩ := Specret.open_row hmutB
            have hblkLt : blk.val < ms.val.length := by
              have := (List.getElem?_eq_some_iff.mp hmAt).1; rwa [cast_usize] at this
            have hidxLt : idx.val < m1.val.length := by
              have := (List.getElem?_eq_some_iff.mp hm1At).1; rwa [cast_usize] at this
            have hm1Spec : ∀ (k : Nat), m1.val[k]? = some true ↔ m.val[k]? = some true := by
              intro k
              by_cases hge : (UScalar.cast .Usize idx : Usize) ≥ m.len
              · rw [ite_eq_left hge] at hm1
                obtain ⟨i4, hi4, hm1⟩ := (bind_eq_ok _ _ _).mp hm1
                obtain ⟨m1', hm1', hm1Val⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
                  (alloc.vec.Vec.resize_spec core.clone.CloneBool m i4 false (by rfl))
                cases Result.ok_injective (hm1'.symm.trans hm1)
                have hi4Gt : m.val.length < i4.val := by
                  have h1 := add1_ok _ _ hi4
                  have h2 : m.val.length ≤ idx.val := by
                    have : m.len.val ≤ (UScalar.cast .Usize idx : Usize).val := hge
                    rwa [cast_usize] at this
                  have h3 : (UScalar.cast .Usize idx : Usize).val = idx.val := cast_usize _
                  omega
                rw [hm1Val, List.resize, ite_eq_left (Nat.zero_le _), List.take_of_length_le (by omega)]
                by_cases hk : k < m.val.length
                · rw [List.getElem?_append_left hk]
                · rw [List.getElem?_append_right (Nat.le_of_not_lt hk)]
                  simp [List.getElem?_eq_none (Nat.le_of_not_lt hk), List.getElem?_replicate]
              · rw [ite_eq_right hge] at hm1
                cases Result.ok_injective hm1; rfl
            refine ⟨by omega, by rw [alloc.vec.Vec.set_val_eq, List.length_set, hmsLen], ?_⟩
            intro b k hb
            have hb' : b < ms.val.length := by
              rw [alloc.vec.Vec.set_val_eq, List.length_set] at hb; exact hb
            by_cases hbb : b = blk.val
            · subst hbb
              have hmsAtB : ((ms.set (UScalar.cast .Usize blk)
                  (m1.set (UScalar.cast .Usize idx) true)).val[blk.val]?) =
                  some (m1.set (UScalar.cast .Usize idx) true) := by
                rw [alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_self hblkLt]
              rw [hmsAtB, Option.bind_some, alloc.vec.Vec.set_val_eq, cast_usize]
              by_cases hkk : k = idx.val
              · subst hkk
                rw [List.getElem?_set_self hidxLt]
                constructor
                · intro _; exact ⟨v, by omega, hbLive, hkAt, blk, idx, rfl, rfl, hdsAt⟩
                · intro _; rfl
              · rw [List.getElem?_set_ne (Ne.symm hkk), hm1Spec k]
                have hprevB := hmsIff blk.val k hb'
                rw [show ms.val[blk.val]? = some m from by rwa [cast_usize] at hmAt,
                    Option.bind_some] at hprevB
                rw [hprevB]
                constructor
                · rintro ⟨u, hu, h1, h2, h3⟩; exact ⟨u, by omega, h1, h2, h3⟩
                · rintro ⟨u, hu, h1, h2, bu, ku, hbu, hku, hdef⟩
                  by_cases huv : u.val = v.val
                  · have hueq : u = v := UScalar.eq_of_val_eq huv
                    subst hueq; rw [hdsAt] at hdef; cases hdef; exact absurd hku.symm hkk
                  · exact ⟨u, by omega, h1, h2, bu, ku, hbu, hku, hdef⟩
            · have hmsAtB : ((ms.set (UScalar.cast .Usize blk)
                  (m1.set (UScalar.cast .Usize idx) true)).val[b]?) = ms.val[b]? := by
                rw [alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_ne (Ne.symm hbb)]
              rw [hmsAtB, hmsIff b k hb']
              constructor
              · rintro ⟨u, hu, h1, h2, h3⟩; exact ⟨u, by omega, h1, h2, h3⟩
              · rintro ⟨u, hu, h1, h2, bu, ku, hbu, hku, hdef⟩
                by_cases huv : u.val = v.val
                · have hueq : u = v := UScalar.eq_of_val_eq huv
                  subst hueq; rw [hdsAt] at hdef; cases hdef; exact absurd hbu.symm hbb
                · exact ⟨u, by omega, h1, h2, bu, ku, hbu, hku, hdef⟩
    · cases Result.ok_injective hstep

/-! ### 7. Whole-block `unbox_ints_loop5` theorem -/

theorem int_blocks_rewrite {p q : ssa.SsaProgram} {fi : Usize}
    {facts updated : opt.facts.Facts} {count : U32} {external : Exports}
    (edit : IntRewrite p q fi facts updated count)
    (hpwf : UnboxIntsProgramCoreWf p fi facts external) :
    edit.rewritten.val.length = edit.analysis.original.blocks.val.length ∧
    ∀ (b : Nat) oldBlk newBlk,
      edit.analysis.original.blocks.val[b]? = some oldBlk →
      edit.rewritten.val[b]? = some newBlk →
      Nonempty (IntBlockMap edit.analysis.original.val_types.val.length
        edit.analysis.kinds edit.analysis.live edit.shadow oldBlk newBlk) := by
  have hcurBlks := edit.current_blocks
  have hinitK : edit.analysis.initialKinds.val.length = edit.analysis.original.val_types.val.length := by
    obtain ⟨out, hspec, hval⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
      (alloc.vec.Vec.resize_spec opt.unbox.Kind.Insts.CoreCloneClone
        (alloc.vec.Vec.new opt.unbox.Kind) edit.analysis.original.val_types.len .No (by rfl))
    cases Result.ok_injective (hspec.symm.trans edit.analysis.allocateKinds)
    simp [hval, alloc.vec.Vec.new]
  obtain ⟨_, hclAt⟩ := classify_loop_invariants hinitK edit.analysis.classify
  have huniq := hpwf.defsUnique _ edit.analysis.originalAt
  have hdefInB := hpwf.defsInBounds _ edit.analysis.originalAt
  have hblksB := hpwf.blocksBound _ edit.analysis.originalAt
  have hinsB := hpwf.instrsBound _ edit.analysis.originalAt
  have hvtB := hpwf.valTypesBound _ edit.analysis.originalAt
  have hdefSites := production_definitions huniq hdefInB edit.analysis.definitionSites
  have hconst_match : ∀ (b : Nat) (oldBlk : ssa.SsaBlock),
      edit.analysis.original.blocks.val[b]? = some oldBlk →
      ∀ ins ∈ oldBlk.instrs.val, ∀ defs dst c,
        opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok defs →
        defs.val.length = 1 → defs.val[0]? = some dst →
        dst.val < edit.analysis.original.val_types.val.length →
        Known edit.analysis.live dst →
        edit.analysis.kinds.val[dst.val]? = some (.Const c) →
        ins = .ConstSmall dst c := by
    intro b oldBlk hblk ins hins defs dst c hdefs _ hdst0 hlt _ hkd
    have hdstU : ∃ du : Usize, du.val = dst.val := ⟨UScalar.cast .Usize dst, cast_usize _⟩
    obtain ⟨du, hdu⟩ := hdstU
    obtain ⟨k, hkAt, hcl⟩ := hclAt du (by simpa [hdu] using hlt)
    rw [hdu] at hkAt; cases Option.some.inj (hkAt.symm.trans hkd)
    obtain ⟨_, b', idx', blk', d', hdefAt, hblk', hins'⟩ :=
      classify_int_value_ne_no hcl (by intro h; cases h)
    obtain ⟨pos, hposLt, hposEq⟩ := List.getElem_of_mem hins
    have hbLt : b < edit.analysis.original.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
    have hbU : ∃ bU : U32, bU.val = b := ⟨UScalar.ofNatCore b (by scalar_tac), rfl⟩
    have hpU : ∃ pU : U32, pU.val = pos :=
      ⟨UScalar.ofNatCore pos (by have := hinsB oldBlk (List.mem_of_getElem? hblk); scalar_tac), rfl⟩
    obtain ⟨bU, hbUEq⟩ := hbU
    obtain ⟨pU, hpUEq⟩ := hpU
    have hdefHere := hdefSites.instr (row := bU) (index := pU) (by rwa [hbUEq])
      (by rw [hpUEq, List.getElem?_eq_getElem hposLt, hposEq]) hdefs (List.mem_of_getElem? hdst0)
    rw [hdu] at hdefAt
    cases Option.some.inj (hdefAt.symm.trans hdefHere)
    rw [hbUEq] at hblk'; cases Option.some.inj (hblk.symm.trans hblk')
    rw [hpUEq, List.getElem?_eq_getElem hposLt, hposEq] at hins'
    have hinsEq := Option.some.inj hins'
    have hdstIn : dst ∈ verifierDestinations ins := by
      rw [← production_destinations hdefs]; exact List.mem_of_getElem? hdst0
    rw [hinsEq] at hdstIn; simp [verifierDestinations] at hdstIn
    rw [hinsEq, hdstIn]
  have harith_match : ∀ (b : Nat) (oldBlk : ssa.SsaBlock),
      edit.analysis.original.blocks.val[b]? = some oldBlk →
      ∀ ins ∈ oldBlk.instrs.val, ∀ defs dst op l r,
        opt.ir.instr_defs ins (alloc.vec.Vec.new ssa.ValId) = ok defs →
        defs.val.length = 1 → defs.val[0]? = some dst →
        dst.val < edit.analysis.original.val_types.val.length →
        Known edit.analysis.live dst →
        edit.analysis.kinds.val[dst.val]? = some (.Arith op l r) →
        ins = arithmeticRow op dst l r := by
    intro b oldBlk hblk ins hins defs dst op l r hdefs _ hdst0 hlt _ hkd
    have hdstU : ∃ du : Usize, du.val = dst.val := ⟨UScalar.cast .Usize dst, cast_usize _⟩
    obtain ⟨du, hdu⟩ := hdstU
    obtain ⟨k, hkAt, hcl⟩ := hclAt du (by simpa [hdu] using hlt)
    rw [hdu] at hkAt; cases Option.some.inj (hkAt.symm.trans hkd)
    obtain ⟨_, b', idx', blk', d', hdefAt, hblk', hins', _⟩ :=
      classify_int_value_ne_no hcl (by intro h; cases h)
    obtain ⟨pos, hposLt, hposEq⟩ := List.getElem_of_mem hins
    have hbLt : b < edit.analysis.original.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
    have hbU : ∃ bU : U32, bU.val = b := ⟨UScalar.ofNatCore b (by scalar_tac), rfl⟩
    have hpU : ∃ pU : U32, pU.val = pos :=
      ⟨UScalar.ofNatCore pos (by have := hinsB oldBlk (List.mem_of_getElem? hblk); scalar_tac), rfl⟩
    obtain ⟨bU, hbUEq⟩ := hbU
    obtain ⟨pU, hpUEq⟩ := hpU
    have hdefHere := hdefSites.instr (row := bU) (index := pU) (by rwa [hbUEq])
      (by rw [hpUEq, List.getElem?_eq_getElem hposLt, hposEq]) hdefs (List.mem_of_getElem? hdst0)
    rw [hdu] at hdefAt
    cases Option.some.inj (hdefAt.symm.trans hdefHere)
    rw [hbUEq] at hblk'; cases Option.some.inj (hblk.symm.trans hblk')
    rw [hpUEq, List.getElem?_eq_getElem hposLt, hposEq] at hins'
    have hinsEq := Option.some.inj hins'
    have hdstIn : dst ∈ verifierDestinations ins := by
      rw [← production_destinations hdefs]; exact List.mem_of_getElem? hdst0
    have harithDest : verifierDestinations (arithmeticRow op d' l r) = [d'] := by
      unfold arithmeticRow; split <;> [rfl; (split <;> rfl)]
    rw [hinsEq, harithDest] at hdstIn; simp at hdstIn
    rw [hinsEq, hdstIn]
  -- Now run `loop_partial` over `edit.rewrite` (`unbox_ints_loop7`).
  obtain ⟨_, hpruned, hpre, hnoKinds⟩ := int_rewrite_no_fix edit hpwf
  have hrun := edit.rewrite
  rw [hpruned, hpre] at hrun
  unfold opt.unbox.unbox_ints_loop7 at hrun
  refine loop_partial _
    (fun (bs, _, b) => b.val ≤ edit.grown.blocks.val.length ∧
      bs.val.length = edit.grown.blocks.val.length ∧
      (∀ j, b.val ≤ j → bs.val[j]? = edit.grown.blocks.val[j]?) ∧
      (∀ j oldBlk newBlk, j < b.val →
        edit.analysis.original.blocks.val[j]? = some oldBlk →
        bs.val[j]? = some newBlk →
        Nonempty (IntBlockMap edit.analysis.original.val_types.val.length
          edit.analysis.kinds edit.analysis.live edit.shadow oldBlk newBlk)))
    (fun (bs, _) => bs.val.length = edit.analysis.original.blocks.val.length ∧
      ∀ (b : Nat) oldBlk newBlk,
        edit.analysis.original.blocks.val[b]? = some oldBlk →
        bs.val[b]? = some newBlk →
        Nonempty (IntBlockMap edit.analysis.original.val_types.val.length
          edit.analysis.kinds edit.analysis.live edit.shadow oldBlk newBlk))
    ?_ _ ⟨Nat.zero_le _, rfl, fun _ _ => rfl, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩ _ hrun
  rintro ⟨bs, n, b⟩ ⟨hble, hlen, htail, hdone⟩
  constructor
  · intro res hstop
    simp only [opt.unbox.unbox_ints_loop7.body] at hstop
    split at hstop
    · simp [bind_eq_ok] at hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hb : b.val = edit.grown.blocks.val.length := by scalar_tac
      refine ⟨by rw [hlen, hcurBlks], fun j oldBlk newBlk h1 h2 => ?_⟩
      have hj : j < b.val := by
        have := (List.getElem?_eq_some_iff.mp h1).1; rw [← hcurBlks] at this; omega
      exact hdone j oldBlk newBlk hj h1 h2
  · rintro ⟨bs', n', b'⟩ hstep
    simp only [opt.unbox.unbox_ints_loop7.body] at hstep
    split at hstep
    · rename_i hlt
      have hltNat : b.val < edit.grown.blocks.val.length := hlt
      obtain ⟨⟨sb, put⟩, hmut, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨sb1, hsb1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨ps, hps, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨⟨n1, out1, newp1⟩, hloop0, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨⟨sb2, put1⟩, hmut1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨⟨n2, out2⟩, hloop1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨⟨sb3, put2⟩, hmut2, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨_, hinc, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      obtain ⟨hsbAt, rfl⟩ := Specret.open_row hmut
      obtain ⟨hsb2At, rfl⟩ := Specret.open_row hmut1
      obtain ⟨hsb3At, rfl⟩ := Specret.open_row hmut2
      have hblt : b.val < bs.val.length := by rw [hlen]; exact hltNat
      have hsb1At := Specret.read_row hsb1
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hblt] at hsb1At
      cases Option.some.inj hsb1At
      have hpsEq : ps = sb.params := (Result.ok_injective ((MergeBlocks.clone_vals sb.params).symm.trans hps)).symm
      subst hpsEq
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hblt] at hsb2At
      cases Option.some.inj hsb2At
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (by rw [alloc.vec.Vec.set_val_eq, List.length_set]; exact hblt)] at hsb3At
      cases Option.some.inj hsb3At
      have hb' := add1_ok _ _ hinc
      have hsbOrig : edit.analysis.original.blocks.val[b.val]? = some sb := by
        rw [← hcurBlks, ← htail b.val (Nat.le_refl _)]; exact hsbAt
      have hparamEmit := loop7_loop0_spec (fun v k hk => (hnoKinds v k hk).2.2.1)
        (by simp [alloc.vec.Vec.with_capacity])
        (by simp [alloc.vec.Vec.with_capacity]) hloop0
      obtain ⟨chunks, hclen, hcemit, hout2⟩ := loop7_loop1_spec hnoKinds
        (hconst_match b.val sb hsbOrig) (harith_match b.val sb hsbOrig) hloop1
      have hsetEq : (((bs.set b { sb with instrs := alloc.vec.Vec.new ssa.SsaInstr }).set b
          { sb with params := newp1, instrs := alloc.vec.Vec.new ssa.SsaInstr }).set b
          { sb with params := newp1, instrs := out2 }).val =
          bs.val.set b.val { sb with params := newp1, instrs := out2 } := by
        simp [alloc.vec.Vec.set_val_eq]
      refine ⟨by omega, by rw [hsetEq, List.length_set, hlen], ?_, ?_⟩
      · intro j hj
        rw [hsetEq, List.getElem?_set_ne (by omega)]
        exact htail j (by omega)
      · intro j oldBlk newBlk hj h1 h2
        by_cases hjb : j < b.val
        · rw [hsetEq, List.getElem?_set_ne (by omega)] at h2
          exact hdone j oldBlk newBlk hjb h1 h2
        · have hjeq : j = b.val := by omega
          subst hjeq
          cases Option.some.inj (hsbOrig.symm.trans h1)
          rw [hsetEq, List.getElem?_set_self hblt] at h2
          cases Option.some.inj h2
          exact ⟨{
            idEq := rfl, termEq := rfl, boxes := out1.val, paramEmit := hparamEmit,
            chunks, chunksLen := hclen, chunksEmit := hcemit, instrsEq := hout2
          }⟩
    · cases Result.ok_injective hstep

end BeamcProofs.Opt.Extracted.UnboxScalar

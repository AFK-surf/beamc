/-
`beam::validate::check_fragment` (`crates/beamc-core/src/beam/validate.rs`, slice Beam), the
certified build's fragment check of one module: when it accepts, every `try` handler label is
immediately followed by `try_case`, every `catch` handler label by `catch_end`
(`HandlerHeadsOf`, the statement of `Top.Fragment.HandlerHeads`), and the field names of each
native record are distinct.
-/
import BeamcCore.Beam.Funs
import BeamcProofs.Frontend.KeysUnique

namespace BeamcProofs.Frontend.FragmentCheck

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Lift.AtomTable (bind_ok_iff add_one_val slice_index_ok vec_index_ok
  vec_index_mut_ok vec_push_ok cast_u32_usize)

/-- The handler-head statement (`Top.Fragment.HandlerHeads`, restated here so that this file
depends on the Beam slice only). -/
def HandlerHeadsOf (m : beam.BeamModule) : Prop :=
  ∀ (i j : Nat) (ins lab : beam.BeamInstr) (l : U32) (n : U64),
    m.code.val[i]? = some ins → (ins.opcode.val = 104 ∨ ins.opcode.val = 62) →
    ins.args.val[1]? = some (.Label l) →
    m.code.val[j]? = some lab → lab.opcode.val = 1 → lab.args.val[0]? = some (.Unsigned n) →
    n.val = l.val →
    ∃ next, m.code.val[j + 1]? = some next ∧
      next.opcode.val = if ins.opcode.val = 104 then 106 else 63

private theorem vec_some {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨hi, rfl⟩ := vec_index_ok h
  exact List.getElem?_eq_getElem hi

private theorem vec_index_of {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
    alloc.vec.Vec.getElem?_Nat_eq, h]

private theorem slice_some {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  obtain ⟨hi, rfl⟩ := slice_index_ok h
  exact List.getElem?_eq_getElem hi

private theorem vlen {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.len v).val = v.val.length := by
  rw [alloc.vec.Vec.len_val]; try rfl

private theorem slen {α : Type} (s : Slice α) : (Slice.len s).val = s.val.length := by
  simp only [Slice.len_val, Slice.length]

private theorem eTry : beam.opcodes.OP_TRY = 104#u16 := by rw [beam.opcodes.OP_TRY]
private theorem eCatch : beam.opcodes.OP_CATCH = 62#u16 := by rw [beam.opcodes.OP_CATCH]
private theorem eLabel : beam.opcodes.OP_LABEL = 1#u16 := by rw [beam.opcodes.OP_LABEL]
private theorem eTryCase : beam.opcodes.OP_TRY_CASE = 106#u16 := by
  rw [beam.opcodes.OP_TRY_CASE]
private theorem eCatchEnd : beam.opcodes.OP_CATCH_END = 63#u16 := by
  rw [beam.opcodes.OP_CATCH_END]

private theorem op_val {o c : U16} (n : Nat) (hc : c.val = n) : o = c ↔ o.val = n := by
  constructor
  · intro e; rw [e, hc]
  · intro e; exact UScalar.eq_of_val_eq (by rw [e, hc])

/-! ### `handler_kinds` -/

/-- The kind a label gets when a handler of kind `bit` names it and it had kind `old`. -/
def newKind (old bit : U8) : U8 := if old = 0#u8 then bit else if old = bit then bit else 3#u8

/-- The kinds a handler label may have once a `try` (104) / `catch` (62) names it. -/
def Allowed (op k : Nat) : Prop := (op = 104 → k = 1 ∨ k = 3) ∧ (op = 62 → k = 2 ∨ k = 3)

/-- After `i` instructions: each `try` / `catch` among them names a label whose kind allows it. -/
def KindsInv (code : List beam.BeamInstr) (kinds : List U8) (i : Nat) : Prop :=
  ∀ a, a < i → ∀ ins, code[a]? = some ins → (ins.opcode.val = 104 ∨ ins.opcode.val = 62) →
    ∃ l : U32, ins.args.val[1]? = some (.Label l) ∧
      ∃ k, kinds[l.val]? = some k ∧ Allowed ins.opcode.val k.val

private theorem allowed_newKind {op : Nat} {k bit : U8} (hk : Allowed op k.val)
    (h0 : op = 104 ∨ op = 62) : Allowed op (newKind k bit).val := by
  have nz : k.val ≠ 0 := by
    obtain ⟨a, b⟩ := hk
    rcases h0 with e | e
    · rcases a e with x | x <;> omega
    · rcases b e with x | x <;> omega
  unfold newKind
  have : ¬ k = 0#u8 := fun e => nz (by rw [e]; rfl)
  rw [if_neg this]
  split
  · rename_i e; rw [← e]; exact hk
  · constructor <;> intro _ <;> right <;> rfl

private theorem allowed_current {op : Nat} {old : U8}
    (h0 : op = 104 ∨ op = 62) :
    Allowed op (newKind old (if op = 104 then 1#u8 else 2#u8)).val := by
  unfold newKind Allowed
  rcases h0 with e | e <;> subst e
  · by_cases c0 : old = 0#u8
    · simp [c0]
    · by_cases c1 : old = 1#u8 <;> simp [c0, c1] <;> decide
  · by_cases c0 : old = 0#u8
    · simp [c0]
    · by_cases c1 : old = 2#u8 <;> simp [c0, c1] <;> decide

/-- One handler arm of `handler_kinds_loop` (the same code for `try` and `catch`). -/
theorem handler_arm {v : alloc.vec.Vec beam.BeamInstr} {kinds : alloc.vec.Vec Std.U8}
    {ok1 : Bool} {i : Std.Usize} {bi : beam.BeamInstr} {kinds1 : alloc.vec.Vec Std.U8}
    {ok2 : Bool} {i2 : Std.Usize} {B : Std.U8}
    (h : (do
        let bit ← ok B
        let l := alloc.vec.Vec.len kinds
        let i3 := alloc.vec.Vec.len bi.args
        let l1 ←
          if i3 = 2#usize
          then
            do
            let ba ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                beam.BeamArg) bi.args 1#usize
            match ba with
            | beam.BeamArg.LiteralInt _ => ok l
            | beam.BeamArg.BigInt _ => ok l
            | beam.BeamArg.Atom _ => ok l
            | beam.BeamArg.XReg _ => ok l
            | beam.BeamArg.YReg _ => ok l
            | beam.BeamArg.FReg _ => ok l
            | beam.BeamArg.Label v1 => ok (UScalar.cast .Usize v1)
            | beam.BeamArg.LiteralRef _ => ok l
            | beam.BeamArg.FloatBits _ => ok l
            | beam.BeamArg.List _ => ok l
            | beam.BeamArg.AllocList _ => ok l
            | beam.BeamArg.TypedReg _ _ _ => ok l
            | beam.BeamArg.Unsigned _ => ok l
            | beam.BeamArg.Nil => ok l
            | beam.BeamArg.Char _ => ok l
          else ok l
        let i4 := alloc.vec.Vec.len kinds
        if l1 < i4
        then
          let i5 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
              kinds l1
          let bit1 ←
            if i5 = 0#u8
            then ok bit
            else if i5 = bit
                 then ok bit
                 else ok 3#u8
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              Std.U8) kinds l1
          let kinds2 := index_mut_back bit1
          ok (kinds2, ok1, i)
        else let i5 := alloc.vec.Vec.len v
             ok (kinds, false, i5)) = ok (kinds1, ok2, i2)) :
    (ok2 = false ∧ i2 = alloc.vec.Vec.len v) ∨
    (ok2 = ok1 ∧ i2 = i ∧ ∃ l : U32, bi.args.val[1]? = some (.Label l) ∧
      ∃ old, kinds.val[l.val]? = some old ∧
        kinds1.val = kinds.val.set l.val
          (newKind old B)) := by
  obtain ⟨bit, hbit, h⟩ := (bind_ok_iff _ _ _).mp h
  cases Result.ok_injective hbit
  try dsimp only at h
  obtain ⟨l1, hl1, h⟩ := (bind_ok_iff _ _ _).mp h
  have hl : l1 = alloc.vec.Vec.len kinds ∨ ∃ v1 : U32, bi.args.val[1]? = some (.Label v1) ∧
      l1 = UScalar.cast .Usize v1 := by
    split at hl1
    · obtain ⟨ba, hba, hl1⟩ := (bind_ok_iff _ _ _).mp hl1
      have hba' := vec_some hba
      cases ba <;> (try dsimp only at hl1)
      all_goals first
        | (left; exact (Result.ok_injective hl1).symm)
        | (right; exact ⟨_, hba', (Result.ok_injective hl1).symm⟩)
    · left; exact (Result.ok_injective hl1).symm
  try dsimp only at h
  split at h
  · rename_i hlt
    obtain ⟨i5, hi5, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨bit1, hbit1, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨⟨x, back⟩, hmut, h⟩ := (bind_ok_iff _ _ _).mp h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨_, hback⟩ := vec_index_mut_ok hmut
    try dsimp only at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨ek, eo, ei⟩ := e
    right
    refine ⟨eo.symm, ei.symm, ?_⟩
    rcases hl with same | ⟨v1, hv1, rfl⟩
    · exfalso; subst same
      have : (alloc.vec.Vec.len kinds).val < (alloc.vec.Vec.len kinds).val := hlt
      omega
    · refine ⟨v1, hv1, i5, ?_, ?_⟩
      · have := vec_some hi5; rwa [cast_u32_usize] at this
      · have hn : bit1 = newKind i5 B := by
          unfold newKind
          by_cases c : i5 = 0#u8
          · rw [if_pos c] at hbit1 ⊢; exact (Result.ok_injective hbit1).symm
          · rw [if_neg c] at hbit1 ⊢
            by_cases c2 : i5 = B
            · rw [if_pos c2] at hbit1 ⊢; exact (Result.ok_injective hbit1).symm
            · rw [if_neg c2] at hbit1 ⊢; exact (Result.ok_injective hbit1).symm
        rw [← ek, hback, cast_u32_usize, hn]
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨_, eo, ei⟩ := e
    left; exact ⟨eo.symm, ei.symm⟩

private theorem kinds_loop_exit (v : alloc.vec.Vec beam.BeamInstr) (kinds : alloc.vec.Vec Std.U8)
    (ok1 : Bool) (i : Std.Usize) (hi : v.val.length ≤ i.val) :
    beam.validate.handler_kinds_loop v kinds ok1 i = ok (kinds, ok1) := by
  unfold beam.validate.handler_kinds_loop
  have : ¬ i < alloc.vec.Vec.len v := fun g => by
    have : i.val < (alloc.vec.Vec.len v).val := g
    rw [vlen] at this; omega
  simp only [this, ↓reduceIte]

theorem kinds_loop (v : alloc.vec.Vec beam.BeamInstr) :
    ∀ (f : Nat) (kinds : alloc.vec.Vec Std.U8) (i : Std.Usize) (out : alloc.vec.Vec Std.U8),
      v.val.length - i.val = f → i.val ≤ v.val.length →
      KindsInv v.val kinds.val i.val →
      beam.validate.handler_kinds_loop v kinds true i = ok (out, true) →
      KindsInv v.val out.val v.val.length := by
  intro f
  induction f with
  | zero =>
    intro kinds i out hf hi inv h
    rw [kinds_loop_exit v kinds true i (by omega)] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.1, show v.val.length = i.val by omega]; exact inv
  | succ f ih =>
    intro kinds i out hf hi inv h
    have hlt : i < alloc.vec.Vec.len v := by
      show i.val < (alloc.vec.Vec.len v).val
      rw [vlen]; omega
    unfold beam.validate.handler_kinds_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨bi, hbi, h⟩ := (bind_ok_iff _ _ _).mp h
    have hbi' := vec_some hbi
    obtain ⟨⟨kinds1, ok2, i2⟩, hif, h⟩ := (bind_ok_iff _ _ _).mp h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨i3, hi3, h⟩ := (bind_ok_iff _ _ _).mp h
    have hi3v := add_one_val hi3
    -- the arm's outcome, as a function of the opcode
    have step : (ok2 = false ∧ i2 = alloc.vec.Vec.len v) ∨
        (ok2 = true ∧ i2 = i ∧ KindsInv v.val kinds1.val (i.val + 1)) := by
      have keep : ∀ (l : U32) (old B : U8), kinds.val[l.val]? = some old →
          (bi.opcode.val = 104 ∨ bi.opcode.val = 62) →
          bi.args.val[1]? = some (.Label l) →
          B = (if bi.opcode = beam.opcodes.OP_TRY then 1#u8 else 2#u8) →
          kinds1.val = kinds.val.set l.val (newKind old B) →
          KindsInv v.val kinds1.val (i.val + 1) := by
        intro l old B hold hop hlab hB hset a ha ins hins hop'
        subst hB
        rcases Nat.lt_or_ge a i.val with lt | ge
        · obtain ⟨l', hl', k, hk, al⟩ := inv a lt ins hins hop'
          refine ⟨l', hl', ?_⟩
          rw [hset]
          by_cases same : l'.val = l.val
          · rw [same] at hk ⊢
            rw [hold] at hk; cases Option.some.inj hk
            refine ⟨newKind old (if bi.opcode = beam.opcodes.OP_TRY then 1#u8 else 2#u8), by simp [List.getElem?_set, (List.getElem?_eq_some_iff.mp hold).1], ?_⟩
            exact allowed_newKind al hop'
          · rw [List.getElem?_set_ne (Ne.symm same)]; exact ⟨k, hk, al⟩
        · have e : a = i.val := by omega
          subst e
          rw [hbi'] at hins; cases Option.some.inj hins
          refine ⟨l, hlab, newKind old (if bi.opcode = beam.opcodes.OP_TRY then 1#u8 else 2#u8), by
            rw [hset]; simp [List.getElem?_set, (List.getElem?_eq_some_iff.mp hold).1], ?_⟩
          have ite : (if bi.opcode = beam.opcodes.OP_TRY then 1#u8 else 2#u8) =
              (if bi.opcode.val = 104 then 1#u8 else 2#u8) := by
            by_cases c : bi.opcode.val = 104
            · rw [if_pos ((op_val 104 (by rw [eTry]; rfl)).mpr c), if_pos c]
            · rw [if_neg (fun g => c ((op_val 104 (by rw [eTry]; rfl)).mp g)), if_neg c]
          rw [ite]
          exact allowed_current hop
      split at hif
      · rename_i cTry
        have hop : bi.opcode.val = 104 := (op_val 104 (by rw [eTry]; rfl)).mp cTry
        rcases handler_arm hif with ⟨a, b⟩ | ⟨a, b, l, hlab, old, hold, hset⟩
        · exact Or.inl ⟨a, b⟩
        · exact Or.inr ⟨a, b, keep l old _ hold (Or.inl hop) hlab (by rw [if_pos cTry]) hset⟩
      · rename_i cTry
        split at hif
        · rename_i cCatch
          have hop : bi.opcode.val = 62 := (op_val 62 (by rw [eCatch]; rfl)).mp cCatch
          rcases handler_arm hif with ⟨a, b⟩ | ⟨a, b, l, hlab, old, hold, hset⟩
          · exact Or.inl ⟨a, b⟩
          · exact Or.inr ⟨a, b, keep l old _ hold (Or.inr hop) hlab (by rw [if_neg cTry]) hset⟩
        · rename_i cCatch
          have e := Result.ok_injective hif
          simp only [Prod.mk.injEq] at e
          obtain ⟨ek, eo, ei⟩ := e
          refine Or.inr ⟨eo.symm, ei.symm, ?_⟩
          rw [← ek]
          intro a ha ins hins hop'
          rcases Nat.lt_or_ge a i.val with lt | ge
          · exact inv a lt ins hins hop'
          · have e : a = i.val := by omega
            subst e
            rw [hbi'] at hins; cases Option.some.inj hins
            exfalso
            rcases hop' with c | c
            · exact cTry ((op_val 104 (by rw [eTry]; rfl)).mpr c)
            · exact cCatch ((op_val 62 (by rw [eCatch]; rfl)).mpr c)
    rcases step with ⟨eo, ei⟩ | ⟨eo, ei, inv1⟩
    · subst eo
      rw [kinds_loop_exit v kinds1 false i3 (by rw [hi3v, ei, vlen]; omega)] at h
      simp at h
    · subst eo
      have ei' : i2.val = i.val := by rw [ei]
      exact ih kinds1 i3 out (by omega) (by omega) (by rw [hi3v, ei]; exact inv1) h

theorem handler_kinds_some {m : beam.BeamModule} {k : alloc.vec.Vec Std.U8}
    (h : beam.validate.handler_kinds m = ok (some k)) : KindsInv m.code.val k.val m.code.val.length := by
  unfold beam.validate.handler_kinds at h
  simp only [lift, bind_ok] at h
  obtain ⟨kinds, -, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨⟨k1, ok1⟩, hl, h⟩ := (bind_ok_iff _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  cases ok1 with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h
    cases Option.some.inj (Result.ok_injective h)
    exact kinds_loop m.code _ kinds 0#usize _ rfl (by simp) (fun a ha => by simp at ha) hl

/-! ### `first_bad_handler` -/

/-- Position `j` is fine: if it is a label of a handler (nonzero kind), the next instruction is
that handler's head. -/
def HeadOk (m : beam.BeamModule) (kinds : List U8) (j : Nat) : Prop :=
  ∀ (uj : Usize) (l : U32), uj.val = j → beam.validate.label_of m uj = ok (some l) →
    ∀ k, kinds[l.val]? = some k → k ≠ 0#u8 →
      ∃ want next, beam.validate.handler_head k = ok want ∧ want ≠ 0#u16 ∧
        m.code.val[j + 1]? = some next ∧ next.opcode = want

private theorem bad_loop_exit (m : beam.BeamModule) (kinds : Slice Std.U8) (bad j : Std.Usize)
    (hj : m.code.val.length ≤ j.val) :
    beam.validate.first_bad_handler_loop m.name m.atoms m.exports m.imports
      m.funs m.literals m.records m.lines m.type_chunk m.code m.max_opcode
      m.label_count m.function_count m.locals m.strings m.line_files m.meta_chunk
      m.attr_chunk m.cinf_chunk m.on_load m.nifs m.code_format kinds bad j = ok bad := by
  unfold beam.validate.first_bad_handler_loop
  have : ¬ j < alloc.vec.Vec.len m.code := fun g => by
    have : j.val < (alloc.vec.Vec.len m.code).val := g
    rw [vlen] at this; omega
  simp only [this, ↓reduceIte]

theorem bad_loop (m : beam.BeamModule) (kinds : Slice Std.U8) :
    ∀ (f : Nat) (j : Std.Usize) (out : Std.Usize),
      m.code.val.length - j.val = f → j.val ≤ m.code.val.length →
      beam.validate.first_bad_handler_loop m.name m.atoms m.exports m.imports
        m.funs m.literals m.records m.lines m.type_chunk m.code m.max_opcode
        m.label_count m.function_count m.locals m.strings m.line_files m.meta_chunk
        m.attr_chunk m.cinf_chunk m.on_load m.nifs m.code_format kinds
        (alloc.vec.Vec.len m.code) j = ok out →
      m.code.val.length ≤ out.val →
      ∀ j', j.val ≤ j' → j' < m.code.val.length → HeadOk m kinds.val j' := by
  intro f
  induction f with
  | zero => intro j out hf hj _ _ j' h1 h2; omega
  | succ f ih =>
    intro j out hf hj h hout j' h1 h2
    have hlt : j < alloc.vec.Vec.len m.code := by
      show j.val < (alloc.vec.Vec.len m.code).val
      rw [vlen]; omega
    unfold beam.validate.first_bad_handler_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨o1, ho1, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨ok1, hok1, h⟩ := (bind_ok_iff _ _ _).mp h
    cases ok1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [bad_loop_exit m kinds j _ (by rw [vlen])] at h
      cases Result.ok_injective h
      omega
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨j1, hj1, h⟩ := (bind_ok_iff _ _ _).mp h
      have hj1v := add_one_val hj1
      rcases Nat.eq_or_lt_of_le h1 with same | later
      · subst same
        intro uj l huj hlo k hk hk0
        have euj : uj = j := UScalar.eq_of_val_eq huj
        subst euj
        have eo : o1 = some l := Result.ok_injective (ho1.symm.trans hlo)
        subst eo
        simp only [lift, bind_ok] at hok1
        have hlk : (UScalar.cast .Usize l).val = l.val := cast_u32_usize l
        have klt : UScalar.cast .Usize l < Slice.len kinds := by
          show (UScalar.cast .Usize l).val < (Slice.len kinds).val
          rw [hlk, slen]; exact (List.getElem?_eq_some_iff.mp hk).1
        simp only [klt, ↓reduceIte] at hok1
        obtain ⟨i6, hi6, hok1⟩ := (bind_ok_iff _ _ _).mp hok1
        have hi6' := slice_some hi6
        rw [hlk, hk] at hi6'
        cases Option.some.inj hi6'
        have nz : (k != 0#u8) = true := by simpa using hk0
        simp only [nz, ↓reduceIte] at hok1
        obtain ⟨want, hwant, hok1⟩ := (bind_ok_iff _ _ _).mp hok1
        obtain ⟨i7, hi7, hok1⟩ := (bind_ok_iff _ _ _).mp hok1
        have hi7v := add_one_val hi7
        split at hok1
        · rename_i lt7
          split at hok1
          · rename_i wnz
            obtain ⟨bi, hbi, hok1⟩ := (bind_ok_iff _ _ _).mp hok1
            have hbi' := vec_some hbi
            rw [hi7v] at hbi'
            refine ⟨want, bi, hwant, by simpa using wnz, hbi', ?_⟩
            have := Result.ok_injective hok1
            simpa using this
          · simp at hok1
        · simp at hok1
      · exact ih j1 out (by omega) (by omega) h hout j' (by omega) h2

theorem first_bad_handler_ok {m : beam.BeamModule} {kinds : Slice Std.U8} {h : Std.Usize}
    (hb : beam.validate.first_bad_handler m kinds = ok h) (hge : m.code.val.length ≤ h.val) :
    ∀ j, j < m.code.val.length → HeadOk m kinds.val j := by
  unfold beam.validate.first_bad_handler at hb
  intro j hj
  exact bad_loop m kinds _ 0#usize h rfl (by simp) hb hge j (by simp) hj

/-! ### Labels -/

theorem label_of_label {m : beam.BeamModule} {j : Nat} {lab : beam.BeamInstr} {n : U64}
    (hj : m.code.val[j]? = some lab) (hop : lab.opcode.val = 1)
    (harg : lab.args.val[0]? = some (.Unsigned n)) (uj : Usize) (huj : uj.val = j) :
    beam.validate.label_of m uj = ok (some (UScalar.cast .U32 n)) := by
  unfold beam.validate.label_of
  have hlt : uj < alloc.vec.Vec.len m.code := by
    show uj.val < (alloc.vec.Vec.len m.code).val
    rw [vlen, huj]; exact (List.getElem?_eq_some_iff.mp hj).1
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      m.code uj = ok lab := vec_index_of (by rw [huj]; exact hj)
  have hl : lab.opcode = beam.opcodes.OP_LABEL := (op_val 1 (by rw [eLabel]; rfl)).mpr hop
  have ha : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg)
      lab.args 0#usize = ok (.Unsigned n) := vec_index_of (by simpa using harg)
  have hne : alloc.vec.Vec.is_empty lab.args = ok false := by
    have positive := (List.getElem?_eq_some_iff.mp harg).1
    simp [alloc.vec.Vec.is_empty, Nat.ne_of_gt positive]
  simp only [hlt, ↓reduceIte, hidx, bind_ok, hl, hne, Bool.false_eq_true, ha, lift]

/-! ### Record fields -/

theorem fields_keys (t : Slice beam.NativeRecordDef) (r : Std.Usize) (nrd : beam.NativeRecordDef)
    (hr : Slice.index_usize t r = ok nrd) :
    ∀ (f : Nat) (keys : alloc.vec.Vec Std.U64) (k : Std.Usize) (out : alloc.vec.Vec Std.U64),
      nrd.field_atoms.val.length - k.val = f → k.val ≤ nrd.field_atoms.val.length →
      keys.val = (nrd.field_atoms.val.take k.val).map (fun a => UScalar.cast .U64 a) →
      beam.validate.first_repeated_fields_loop0_loop0 t r keys k = ok out →
      out.val = nrd.field_atoms.val.map (fun a => UScalar.cast .U64 a) := by
  intro f
  induction f with
  | zero =>
    intro keys k out hf hk hkeys h
    unfold beam.validate.first_repeated_fields_loop0_loop0 at h
    rw [hr] at h
    simp only [bind_ok] at h
    have : ¬ k < alloc.vec.Vec.len nrd.field_atoms := fun g => by
      have : k.val < (alloc.vec.Vec.len nrd.field_atoms).val := g
      rw [vlen] at this; omega
    simp only [this, ↓reduceIte] at h
    cases Result.ok_injective h
    rw [hkeys, show k.val = nrd.field_atoms.val.length by omega, List.take_length]
  | succ f ih =>
    intro keys k out hf hk hkeys h
    unfold beam.validate.first_repeated_fields_loop0_loop0 at h
    rw [hr] at h
    simp only [bind_ok] at h
    have hlt : k < alloc.vec.Vec.len nrd.field_atoms := by
      show k.val < (alloc.vec.Vec.len nrd.field_atoms).val
      rw [vlen]; omega
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨a, ha, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨hai, hav⟩ := vec_index_ok ha
    simp only [lift, bind_ok] at h
    obtain ⟨keys1, hk1, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨k1, hk1', h⟩ := (bind_ok_iff _ _ _).mp h
    have hkv := add_one_val hk1'
    refine ih keys1 k1 out (by omega) (by omega) ?_ h
    rw [vec_push_ok hk1, hkeys, hkv, List.take_succ, List.map_append,
      List.getElem?_eq_getElem hai, hav]
    rfl

private theorem cast_u64_val (a : U32) : (UScalar.cast .U64 a).val = a.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

theorem fields_loop (t : Slice beam.NativeRecordDef) :
    ∀ (f : Nat) (r out : Std.Usize),
      t.val.length - r.val = f → r.val ≤ t.val.length →
      (∀ a, a < r.val → ∀ x, t.val[a]? = some x → (x.field_atoms.val.map (·.val)).Nodup) →
      beam.validate.first_repeated_fields_loop0 t (Slice.len t) r = ok out →
      t.val.length ≤ out.val →
      ∀ (a : Nat) x, t.val[a]? = some x → (x.field_atoms.val.map (·.val)).Nodup := by
  intro f
  induction f with
  | zero =>
    intro r out hf hr inv _ _ a x hx
    exact inv a (by have := (List.getElem?_eq_some_iff.mp hx).1; omega) x hx
  | succ f ih =>
    intro r out hf hr inv h hout
    have hlt : r < Slice.len t := by
      show r.val < (Slice.len t).val
      rw [slen]; omega
    unfold beam.validate.first_repeated_fields_loop0 at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨nrd, hnrd, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨keys1, hkeys1, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨o, ho, h⟩ := (bind_ok_iff _ _ _).mp h
    have hk := fields_keys t r nrd hnrd _ _ 0#usize keys1 rfl (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) hkeys1
    cases o with
    | some _ =>
      exfalso
      simp only [core.option.Option.is_some, ↓reduceIte] at h
      unfold beam.validate.first_repeated_fields_loop0 at h
      have : ¬ Slice.len t < Slice.len t := fun g => by
        have : (Slice.len t).val < (Slice.len t).val := g
        omega
      simp only [this, ↓reduceIte] at h
      cases Result.ok_injective h
      omega
    | none =>
      simp only [core.option.Option.is_some, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨r1, hr1, h⟩ := (bind_ok_iff _ _ _).mp h
      have hr1v := add_one_val hr1
      have nd := KeysUnique.first_repeated_key_none ho
      have nd' : (nrd.field_atoms.val.map (·.val)).Nodup := by
        have e : (alloc.vec.Vec.deref keys1).val = keys1.val := KeysUnique.deref_val keys1
        rw [e, hk] at nd
        have nd2 := nd.map (f := fun x : U64 => x.val) (fun x y e => UScalar.eq_of_val_eq e)
        rw [List.map_map] at nd2
        have : ((fun x : U64 => x.val) ∘ fun a : U32 => UScalar.cast .U64 a) = fun a : U32 => a.val :=
          funext cast_u64_val
        rwa [this] at nd2
      have hnrd' := slice_some hnrd
      refine ih r1 out (by omega) (by omega) ?_ h hout
      intro a ha x hx
      rcases Nat.lt_or_ge a r.val with lt | ge
      · exact inv a lt x hx
      · have e : a = r.val := by omega
        subst e
        rw [hnrd'] at hx; cases Option.some.inj hx
        exact nd'

/-! ### The check -/

/-! ### Operand shapes of the second fragment batch -/

/-- Every instruction has an operand shape `fragment_shape_ok` accepts. -/
def ShapedAll (m : beam.BeamModule) : Prop :=
  ∀ (j : Nat) (ins : beam.BeamInstr), m.code.val[j]? = some ins →
    beam.validate.fragment_shape_ok m ins = ok true

private theorem unshaped_loop_exit (m : beam.BeamModule) (bad j : Std.Usize)
    (hj : m.code.val.length ≤ j.val) :
    beam.validate.first_unshaped_loop m.name m.atoms m.exports m.imports
      m.funs m.literals m.records m.lines m.type_chunk m.code m.max_opcode
      m.label_count m.function_count m.locals m.strings m.line_files m.meta_chunk
      m.attr_chunk m.cinf_chunk m.on_load m.nifs m.code_format bad j = ok bad := by
  unfold beam.validate.first_unshaped_loop
  have : ¬ j < alloc.vec.Vec.len m.code := fun g => by
    have : j.val < (alloc.vec.Vec.len m.code).val := g
    rw [vlen] at this; omega
  simp only [this, ↓reduceIte]

theorem unshaped_loop (m : beam.BeamModule) :
    ∀ (f : Nat) (j : Std.Usize) (out : Std.Usize),
      m.code.val.length - j.val = f → j.val ≤ m.code.val.length →
      beam.validate.first_unshaped_loop m.name m.atoms m.exports m.imports
        m.funs m.literals m.records m.lines m.type_chunk m.code m.max_opcode
        m.label_count m.function_count m.locals m.strings m.line_files m.meta_chunk
        m.attr_chunk m.cinf_chunk m.on_load m.nifs m.code_format
        (alloc.vec.Vec.len m.code) j = ok out →
      m.code.val.length ≤ out.val →
      ∀ j', j.val ≤ j' → ∀ ins, m.code.val[j']? = some ins →
        beam.validate.fragment_shape_ok m ins = ok true := by
  intro f
  induction f with
  | zero =>
    intro j out hf hj _ _ j' h1 ins hins
    have := (List.getElem?_eq_some_iff.mp hins).1
    omega
  | succ f ih =>
    intro j out hf hj h hout j' h1 ins hins
    have hlt : j < alloc.vec.Vec.len m.code := by
      show j.val < (alloc.vec.Vec.len m.code).val
      rw [vlen]; omega
    unfold beam.validate.first_unshaped_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨bi, hbi, h⟩ := (bind_ok_iff _ _ _).mp h
    obtain ⟨b, hb, h⟩ := (bind_ok_iff _ _ _).mp h
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [unshaped_loop_exit m j _ (by rw [vlen])] at h
      cases Result.ok_injective h
      omega
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨j1, hj1, h⟩ := (bind_ok_iff _ _ _).mp h
      have hj1v := add_one_val hj1
      rcases Nat.eq_or_lt_of_le h1 with same | later
      · subst same
        have e := vec_some hbi
        rw [hins] at e
        cases Option.some.inj e
        exact hb
      · exact ih j1 out (by omega) (by omega) h hout j' (by omega) ins hins

theorem first_unshaped_ok {m : beam.BeamModule} {u : Std.Usize}
    (hu : beam.validate.first_unshaped m = ok u) (hge : m.code.val.length ≤ u.val) :
    ShapedAll m := by
  unfold beam.validate.first_unshaped at hu
  intro j ins hins
  exact unshaped_loop m _ 0#usize u rfl (by simp) hu hge j (by simp) ins hins

/-- **`check_fragment m` accepts ⇒ handler heads, distinct record field names and the second
batch's operand shapes.** -/
theorem check_fragment_ok {m : beam.BeamModule}
    (h : beam.validate.check_fragment m = ok (.Ok ())) :
    HandlerHeadsOf m ∧ (∀ r ∈ m.records.val, (r.field_atoms.val.map (·.val)).Nodup) ∧
      ShapedAll m := by
  unfold beam.validate.check_fragment at h
  obtain ⟨o, ho, h⟩ := (bind_ok_iff _ _ _).mp h
  cases o with
  | none =>
    obtain ⟨ce, -, h⟩ := (bind_ok_iff _ _ _).mp h
    cases Result.ok_injective h
  | some k =>
    try dsimp only at h
    obtain ⟨hb, hhb, h⟩ := (bind_ok_iff _ _ _).mp h
    split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨ce, -, h⟩ := (bind_ok_iff _ _ _).mp h
      cases Result.ok_injective h
    · rename_i hge
      have hge' : m.code.val.length ≤ hb.val := by
        have : ¬ hb.val < (alloc.vec.Vec.len m.code).val := hge
        rw [vlen] at this; omega
      obtain ⟨rr, hrr, h⟩ := (bind_ok_iff _ _ _).mp h
      split at h
      · simp only [lift, bind_ok] at h
        obtain ⟨ce, -, h⟩ := (bind_ok_iff _ _ _).mp h
        cases Result.ok_injective h
      · rename_i rge
        have rge' : m.records.val.length ≤ rr.val := by
          have : ¬ rr.val < (alloc.vec.Vec.len m.records).val := rge
          rw [vlen] at this; omega
        obtain ⟨u, hu, h⟩ := (bind_ok_iff _ _ _).mp h
        have uge' : m.code.val.length ≤ u.val := by
          split at h
          · simp only [lift, bind_ok] at h
            obtain ⟨ce, -, h⟩ := (bind_ok_iff _ _ _).mp h
            cases Result.ok_injective h
          · rename_i uge
            have : ¬ u.val < (alloc.vec.Vec.len m.code).val := uge
            rw [vlen] at this; omega
        refine ⟨?_, ?_, first_unshaped_ok hu uge'⟩
        · have kinv := handler_kinds_some ho
          have heads := first_bad_handler_ok hhb hge'
          intro i j ins lab l n hins hop hlab hj hlop hn hnl
          obtain ⟨l', hl', kk, hkk, al⟩ := kinv i (List.getElem?_eq_some_iff.mp hins).1 ins hins hop
          rw [hlab] at hl'
          have el : l = l' := by
            have := Option.some.inj hl'
            cases this; rfl
          subst el
          have hjlt : j < m.code.val.length := (List.getElem?_eq_some_iff.mp hj).1
          obtain ⟨uj, huj⟩ : ∃ uj : Usize, uj.val = j :=
            ⟨⟨BitVec.ofNat _ j⟩, by
              simp only [UScalar.val]; rw [BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (by have := m.code.property; scalar_tac)⟩
          have hlo := label_of_label hj hlop hn uj huj
          have ecast : UScalar.cast .U32 n = l := UScalar.eq_of_val_eq (by
            rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by have := l.hBounds; scalar_tac)]
            exact hnl)
          rw [ecast] at hlo
          have knz : kk ≠ 0#u8 := by
            intro e; subst e
            obtain ⟨a, b⟩ := al
            rcases hop with c | c
            · rcases a c with x | x <;> simp at x
            · rcases b c with x | x <;> simp at x
          obtain ⟨want, next, hw, wnz, hnext, hwe⟩ :=
            heads j hjlt uj l huj hlo kk (by rw [KeysUnique.deref_val]; simpa using hkk) knz
          refine ⟨next, hnext, ?_⟩
          rw [hwe]
          unfold beam.validate.handler_head at hw
          obtain ⟨a, b⟩ := al
          split at hw
          · rename_i c1
            cases Result.ok_injective hw
            have : ins.opcode.val = 104 := by
              rcases hop with c | c
              · exact c
              · rcases b c with x | x <;> rw [c1] at x <;> simp at x
            rw [if_pos this, eTryCase]; rfl
          · rename_i c1
            split at hw
            · rename_i c2
              cases Result.ok_injective hw
              have : ins.opcode.val = 62 := by
                rcases hop with c | c
                · rcases a c with x | x <;> rw [c2] at x <;> simp at x
                · exact c
              rw [if_neg (by omega), eCatchEnd]; rfl
            · cases Result.ok_injective hw
              exact absurd rfl wnz
        · intro r hr
          obtain ⟨a, ha, hra⟩ := List.getElem_of_mem hr
          have fl := fields_loop (alloc.vec.Vec.deref m.records) _ 0#usize rr rfl (by simp)
            (fun a ha => by simp at ha) hrr (by rw [KeysUnique.deref_val]; exact rge')
          rw [KeysUnique.deref_val] at fl
          exact fl a r (by rw [← hra]; exact List.getElem?_eq_getElem ha)

/-! ### `beam::check_fragment`: every module of the program -/

private theorem fragment_loop_exit (mods : Slice beam.BeamModule) (err : Option CompileError)
    (i : Std.Usize) (hi : mods.val.length ≤ i.val) :
    beam.check_fragment_loop mods true err i = ok err := by
  unfold beam.check_fragment_loop
  have : ¬ i < Slice.len mods := fun g => by
    have : i.val < (Slice.len mods).val := g
    rw [slen] at this; omega
  simp only [↓reduceIte, this]

theorem fragment_loop (mods : Slice beam.BeamModule) :
    ∀ (f : Nat) (i : Std.Usize), mods.val.length - i.val = f → i.val ≤ mods.val.length →
      (∀ a, a < i.val → ∀ m, mods.val[a]? = some m →
        beam.validate.check_fragment m = ok (.Ok ())) →
      beam.check_fragment_loop mods true none i = ok none →
      ∀ (a : Nat) m, mods.val[a]? = some m → beam.validate.check_fragment m = ok (.Ok ()) := by
  intro f
  induction f with
  | zero =>
    intro i hf hi inv _ a m hm
    exact inv a (by have := (List.getElem?_eq_some_iff.mp hm).1; omega) m hm
  | succ f ih =>
    intro i hf hi inv h
    have hlt : i < Slice.len mods := by
      show i.val < (Slice.len mods).val
      rw [slen]; omega
    unfold beam.check_fragment_loop at h
    simp only [↓reduceIte, hlt] at h
    obtain ⟨bm, hbm, h⟩ := (bind_ok_iff _ _ _).mp h
    have hbm' := slice_some hbm
    obtain ⟨r, hr, h⟩ := (bind_ok_iff _ _ _).mp h
    cases r with
    | Err ce =>
      try dsimp only at h
      rw [fragment_loop_exit mods _ _ (by rw [slen])] at h
      simp at h
    | Ok u =>
      cases u
      try dsimp only at h
      obtain ⟨i2, hi2, h⟩ := (bind_ok_iff _ _ _).mp h
      have hi2v := add_one_val hi2
      refine ih i2 (by omega) (by omega) ?_ h
      intro a ha m hm
      rcases Nat.lt_or_ge a i.val with lt | ge
      · exact inv a lt m hm
      · have e : a = i.val := by omega
        subst e
        rw [hbm'] at hm; cases Option.some.inj hm
        exact hr

/-- **`beam::check_fragment mods true` accepts ⇒ every module passed `check_fragment`.** -/
theorem check_fragment_all {mods : Slice beam.BeamModule}
    (h : beam.check_fragment mods true = ok (.Ok ())) :
    ∀ m ∈ mods.val, beam.validate.check_fragment m = ok (.Ok ()) := by
  unfold beam.check_fragment at h
  obtain ⟨err, herr, h⟩ := (bind_ok_iff _ _ _).mp h
  cases err with
  | some ce => simp at h
  | none =>
    intro m hm
    obtain ⟨a, ha, hma⟩ := List.getElem_of_mem hm
    exact fragment_loop mods _ 0#usize rfl (by simp) (fun a ha => by simp at ha) herr a m
      (by rw [← hma]; exact List.getElem?_eq_getElem ha)

end BeamcProofs.Frontend.FragmentCheck

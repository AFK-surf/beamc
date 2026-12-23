import BeamcProofs.RouteB.Checker.BifKeysOrigin
import BeamcProofs.Sim.F0.HopRows
import BeamcProofs.Sim.F0.TailDirectRow

/-!
# `TAILMFA-U1` cell 4: a BIF key of a certified function names an F0 builtin (V5)

`f0Builtin_of_hasKey`: in a function the certificate covers (`F0RowsT`, with every row a boundary:
`cover`, Narrow's `Checked.certCover`, #1853), a key `has_key` finds in `bif_keys fc.fn abi`
(`ps.bifs`) names an `F0Builtin`. The key is a `CallBif` instruction's or a `TailCallBif`
terminator's (`BifKeysOrigin.key_origin`); a `CallBif` row has no certified row shape (`RowCert`),
so there is none, and a `TailCallBif` row's certified shapes are `tail_mfa` and `tail_bif_direct`,
which both carry `F0Builtin`. The list itself (`bif_first`, the whole BIF-first table) is wider than `f0Builtins`:
the fact is the certificate's, at each site.

**Scope**: both premises come from the strict linear checker's acceptance (Narrow's `Checked`), which a
CUT build (`--certified --cut-switch`) does not run, although `bif_keys` is the CUT checker's own
function. So `f0Builtin_of_hasKey` does not apply to a CUT run as is: there the fact has to be derived
from `check_program_cut`'s acceptance.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.BifKeysF0

open BeamcCore.CertCheck BeamcCore.Opt
open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.F0 BeamcProofs.Sim.MachEv BeamcProofs.Sim.MachRel
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open BeamcProofs.RouteB.Checker.BifKeysOrigin

/-! ## Row positions are unique -/

private theorem blockPc_succ' (f : ssa.SsaFunction) (base i : Nat) (inside : i < f.blocks.val.length) :
    blockPc f base (i + 1) = blockPc f base i + f.blocks.val[i].instrs.val.length + 1 := by
  simp only [blockPc, List.take_succ_eq_append_getElem inside, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

private theorem blockPc_gap' (f : ssa.SsaFunction) (base : Nat) {i j : Nat}
    (order : i < j) (within : j ≤ f.blocks.val.length) (inside : i < f.blocks.val.length) :
    blockPc f base i + f.blocks.val[i].instrs.val.length + 1 ≤ blockPc f base j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases same : i = j
    · subst same; rw [blockPc_succ' f base i inside]
    · have prior := ih (by omega) (by omega)
      rw [blockPc_succ' f base j (by omega)]
      omega

/-- Two positions `(row, col)` with `col ≤` the row's instruction count are the same row of the
function only if they are the same position. -/
theorem pos_unique {f : ssa.SsaFunction} {base r1 r2 c1 c2 : Nat} {b1 b2 : ssa.SsaBlock}
    (h1 : f.blocks.val[r1]? = some b1) (h2 : f.blocks.val[r2]? = some b2)
    (hc1 : c1 ≤ b1.instrs.val.length) (hc2 : c2 ≤ b2.instrs.val.length)
    (eq : blockPc f base r1 + c1 = blockPc f base r2 + c2) : r1 = r2 ∧ c1 = c2 := by
  obtain ⟨i1, rfl⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨i2, rfl⟩ := List.getElem?_eq_some_iff.mp h2
  rcases Nat.lt_trichotomy r1 r2 with lt | e | gt
  · have := blockPc_gap' f base lt (Nat.le_of_lt i2) i1; omega
  · subst e; exact ⟨rfl, by omega⟩
  · have := blockPc_gap' f base gt (Nat.le_of_lt i1) i2; omega

theorem instr_not_term {fc : FuncCert} {pc : Nat} {ins : ssa.SsaInstr} {term : ssa.SsaTerm}
    (hi : fc.InstrAt pc ins) (ht : fc.TermAt pc term) : False := by
  obtain ⟨r1, b1, c1, hb1, hins, rfl⟩ := hi
  obtain ⟨r2, b2, hb2, -, he⟩ := ht
  have hc1 : c1 < b1.instrs.val.length := (List.getElem?_eq_some_iff.mp hins).1
  obtain ⟨rfl, hc⟩ := pos_unique hb1 hb2 (Nat.le_of_lt hc1) (le_refl _) he
  rw [hb1] at hb2; cases hb2; omega

theorem term_unique {fc : FuncCert} {pc : Nat} {t1 t2 : ssa.SsaTerm}
    (h1 : fc.TermAt pc t1) (h2 : fc.TermAt pc t2) : t1 = t2 := by
  obtain ⟨r1, b1, hb1, rfl, rfl⟩ := h1
  obtain ⟨r2, b2, hb2, rfl, he⟩ := h2
  obtain ⟨rfl, -⟩ := pos_unique hb1 hb2 (le_refl _) (le_refl _) he
  rw [hb1] at hb2; cases hb2; rfl

theorem instr_unique {fc : FuncCert} {pc : Nat} {i1 i2 : ssa.SsaInstr}
    (h1 : fc.InstrAt pc i1) (h2 : fc.InstrAt pc i2) : i1 = i2 := by
  obtain ⟨r1, b1, c1, hb1, hi1, rfl⟩ := h1
  obtain ⟨r2, b2, c2, hb2, hi2, he⟩ := h2
  have l1 : c1 < b1.instrs.val.length := (List.getElem?_eq_some_iff.mp hi1).1
  have l2 : c2 < b2.instrs.val.length := (List.getElem?_eq_some_iff.mp hi2).1
  obtain ⟨rfl, rfl⟩ := pos_unique hb1 hb2 (Nat.le_of_lt l1) (Nat.le_of_lt l2) he
  rw [hb1] at hb2; cases hb2; rw [hi1] at hi2; cases hi2; rfl

/-! ## The certified shape of a BIF row -/

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
  {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {code : FullSsa.Program} {cert : Cert}

/-- A `CallBif` instruction is no certified row. -/
theorem no_callBif {g : Nat} {fc : FuncCert} {rank : Nat → Nat} {pc : Nat}
    (row : RowCert arch abi prog tbl unpack code g fc rank pc) {d m f args e}
    (hi : fc.InstrAt pc (.CallBif d m f args e)) : False := by
  rcases row with ⟨n, h, -⟩ | ⟨d', ins, sigs, shape, -, h, -⟩ | ⟨cost, ops, moves, k, h, -⟩ |
      ⟨target, a, b, empty, h, -⟩ | ⟨vs, v, h, -⟩ | ⟨tag, reason, cls, h, -⟩ | ⟨m', f', a, h, -⟩
  · cases instr_unique hi h
  · have := instr_unique hi h
    rcases shape with ⟨n, rfl⟩ | ⟨a, rfl⟩ | rfl <;> cases this
  · cases instr_unique hi h
  all_goals exact instr_not_term hi h

/-- A certified `TailCallBif` row is `tail_mfa` or `tail_bif_direct`; both name an F0 builtin. -/
theorem tailCallBif_f0 {g : Nat} {fc : FuncCert} {rank : Nat → Nat} {pc : Nat}
    (row : RowCert arch abi prog tbl unpack code g fc rank pc) {m f args}
    (ht : fc.TermAt pc (.TailCallBif m f args)) :
    F0Builtin (prog.atomName m.val) (prog.atomName f.val) args.val.length := by
  rcases row with ⟨n, h, -⟩ | ⟨d', ins, sigs, -, -, h, -⟩ | ⟨cost, ops, moves, k, h, -⟩ |
      ⟨target, a, b, empty, h, -⟩ | ⟨vs, v, h, -⟩ | ⟨tag, reason, cls, h, -⟩ |
      ⟨m', f', a, h, -, f0, -⟩
  · exact (instr_not_term h ht).elim
  · exact (instr_not_term h ht).elim
  · exact (instr_not_term h ht).elim
  · cases term_unique ht h
  · cases term_unique ht h
  · cases term_unique ht h
  · cases term_unique ht h; exact f0

/-- A BIF site's certified boundary is not a local tail call row (`TailRowCert`: its terminator is
`TailCallDirect`), a literal row (`LitRowCert`: its instruction is `ConstLiteral`), a cons row
(`ConsRowCert`: its instruction is `ConsHead` or `ConsTail`) a switch row (`SwitchRowCert`) or a
comparison row (`CmpRowCert`: its instruction is a `Prim`). -/
private theorem site_f0 {tails : Prop} {p : ssa.SsaProgram} {g : Nat} {fc : FuncCert}
    {rank : Nat → Nat} {pc : Nat}
    (row : RowCert arch abi prog tbl unpack code g fc rank pc ∨
      (tails ∧ TailRowCert arch abi prog tbl p cert g fc pc) ∨
      LitRowCert W arch abi prog cert p g fc pc ∨
      ConsRowCert arch abi prog g fc pc ∨ SwitchRowCert arch abi prog g fc pc ∨
      CmpRowCert arch abi prog g fc pc)
    {m f args} (ht : fc.TermAt pc (.TailCallBif m f args)) :
    F0Builtin (prog.atomName m.val) (prog.atomName f.val) args.val.length := by
  rcases row with row | ⟨-, _, _, _, _, -, tat, -⟩ | ⟨_, _, lit, -⟩ |
      ⟨_, _, tail, cons, -⟩ | ⟨_, _, _, _, sw, -⟩ | ⟨_, _, _, _, _, _, _, _, _, cmp, -⟩
  · exact tailCallBif_f0 row ht
  · cases term_unique ht tat
  · exact (instr_not_term lit ht).elim
  · exact (instr_not_term cons ht).elim
  · cases term_unique ht sw
  · exact (instr_not_term cmp ht).elim

private theorem site_noCallBif {tails : Prop} {p : ssa.SsaProgram} {g : Nat} {fc : FuncCert}
    {rank : Nat → Nat} {pc : Nat}
    (row : RowCert arch abi prog tbl unpack code g fc rank pc ∨
      (tails ∧ TailRowCert arch abi prog tbl p cert g fc pc) ∨
      LitRowCert W arch abi prog cert p g fc pc ∨
      ConsRowCert arch abi prog g fc pc ∨ SwitchRowCert arch abi prog g fc pc ∨
      CmpRowCert arch abi prog g fc pc)
    {d m f args e} (hi : fc.InstrAt pc (.CallBif d m f args e)) : False := by
  rcases row with row | ⟨-, _, _, _, _, -, tat, -⟩ | ⟨_, _, lit, -⟩ |
      ⟨_, _, tail, cons, -⟩ | ⟨_, _, _, _, sw, -⟩ | ⟨_, _, _, _, _, _, _, _, _, cmp, -⟩
  · exact no_callBif row hi
  · exact instr_not_term hi tat
  · cases instr_unique hi lit
  · have := instr_unique hi cons
    cases tail <;> simp [consInstr] at this
  · exact instr_not_term hi sw
  · cases instr_unique hi cmp

/-- **`TAILMFA-U1` cell 4**: a key `has_key` finds in a covered certified function's BIF keys
(`ps.bifs = bif_keys fc.fn abi`) names an F0 builtin. Stated over the rows with tail calls
(`F0RowsT tails`, Narrow's `Checked.rows`); `cover` is Narrow's `Checked.certCover g fc hfc`
(or `CertCheck.checkFunc_cover`). -/
theorem f0Builtin_of_hasKey {tails : Prop} {p : ssa.SsaProgram}
    (rows : F0RowsT tails arch abi prog tbl unpack p code cert) {g : Nat}
    {fc : FuncCert} (hfc : cert.funcs g = some fc)
    (cover : ∀ pc, fc.RowAt pc → (fc.opAt pc).isSome ∨
      ∃ c yes ys no ns, fc.TermAt pc (.Branch c yes ys no ns))
    {pabi : certcheck_mach.path_check.Abi} {keys : alloc.vec.Vec Key}
    (hk : certcheck_mach.path_check.bif_keys fc.fn pabi = ok keys) {x : Key}
    (h : certcheck_mach.path_check.has_key (alloc.vec.Vec.deref keys) x = ok true) :
    F0Builtin (prog.atomName x.1.val) (prog.atomName x.2.1.val) x.2.2.val := by
  obtain ⟨rank, hrow⟩ := rows g fc hfc
  obtain ⟨blk, hblk, hsite⟩ := key_origin hk h
  obtain ⟨r, hr⟩ := List.getElem?_of_mem hblk
  rcases hsite with ⟨c, hc, d, m, f, args, e, hins, rfl⟩ | ⟨m, f, args, hterm, rfl⟩
  · have hi : fc.InstrAt (blockPc fc.fn fc.base r + c) (.CallBif d m f args e) :=
      ⟨r, blk, c, hr, by rw [List.getElem?_eq_getElem hc, hins], rfl⟩
    obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.mp ((cover _ (.inl ⟨_, hi⟩)).resolve_right
      (fun ⟨_, _, _, _, _, hbr⟩ => instr_not_term hi hbr))
    exact (site_noCallBif (hrow _ k hk') hi).elim
  · have ht : fc.TermAt (blockPc fc.fn fc.base r + blk.instrs.val.length) (.TailCallBif m f args) :=
      ⟨r, blk, hr, hterm, rfl⟩
    obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.mp ((cover _ (.inr ⟨_, ht⟩)).resolve_right
      (fun ⟨_, _, _, _, _, hbr⟩ => by cases term_unique ht hbr))
    have := site_f0 (hrow _ k hk') ht
    simpa [alloc.vec.Vec.len] using this

end BeamcProofs.RouteB.Checker.BifKeysF0

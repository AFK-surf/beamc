/-
# F0 templates: the silent rows (`line`, `const`)

Table entries `line: (no code)` and `const: (no code) | Imm(ENC c) ~ d` (`table.rs`): the Mach
instance of these rows is empty. The certificate gives the next row the same boundary op
(`SilentRowOk.empty`), keeps every other location (`keep`), and gives a constant's destination no
location or the immediate `ENC c` (`imm`, `ImmFor`): small `c << 4 | 0xF`, atom `a << 6 | 0xB`,
nil `0x1B`, `I64` `c`.

**Lemmas.** `silent_line` and `silent_const`: from `MachRel s t` with `t` at such a row, the
`FullSsa` step at `t` emits no event and `MachRel s t'` holds at the stepped `t'`, with **zero
Mach steps** (the same `s`). `machRel_advance` is the common part: a relation survives a source
step to the next row whose registers are still represented at the next row's locations.

**How the hop uses them (`TemplateSim`).** `TemplateSim.step` completes an instance with a source
`Segment` of `n ≥ 1` steps; `n` is not bounded above. The in-flight relation of the template that
follows a run of silent rows absorbs them as an event-free prefix of that segment
(`Rin m t k := ∃ t₀, silent prefix t →* t₀ ∧ Rin₀ m t₀ k`); its `ends` case prepends the same
prefix. No change to `TemplateSim` is needed.
-/
import BeamcProofs.Sim.MachRel

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot operand instr instrDests slot_injective
  instr_term_small)
open MachEv MachRel
open beamc_core

/-- The private helpers of `CoreToFullSsa`, by name (as in `Opt/FullPassSound/TypedRegs.lean`). -/
local elab "coreLowering%" helper:ident : term => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))

variable {W : Type}

/-- `ENC c` (`table.rs`, `Form::Const`): the word of a constant row's value. -/
def ImmFor (fn : ssa.SsaFunction) : ssa.SsaInstr → BitVec 64 → Prop
  | .ConstSmall d n, w =>
    (SsaSym.TyIs fn d .Term ∧ IsFixnum n.val ∧ w = BitVec.ofNat 64 (encodeSmall n.val).toNat) ∨
    (SsaSym.TyIs fn d .I64 ∧ w = BitVec.ofInt 64 n.val)
  | .ConstAtom _ a, w => a.val < 2 ^ 32 ∧ w = BitVec.ofNat 64 (encodeAtom a.val).toNat
  | .ConstNil _, w => w = BitVec.ofNat 64 termNil.toNat
  | _, _ => False

/-- The rows with an empty Mach instance. -/
def SilentForm : ssa.SsaInstr → Prop
  | .Line _ | .ConstSmall .. | .ConstAtom .. | .ConstNil _ => True
  | _ => False

/-- **The certificate of a silent row** at `pc` (`table.rs` `line` / `const`). -/
structure SilentRowOk (fc : FuncCert) (pc : Nat) (ins : ssa.SsaInstr) : Prop where
  form : SilentForm ins
  /-- No code: the next row's instance starts at the same op. -/
  empty : fc.opAt (pc + 1) = fc.opAt pc
  /-- Other values keep their locations. -/
  keep : ∀ id l, id ∉ instrDests ins → fc.loc (pc + 1) id = some l → fc.loc pc id = some l
  /-- A constant is not kept anywhere: it is `ENC c`, materialised at its uses. -/
  imm : ∀ d ∈ instrDests ins, ∀ l, fc.loc (pc + 1) d = some l → ∃ w, l = .imm w ∧ ImmFor fc.fn ins w

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-- **The common step.** A source step to the next row of the same frame, with registers that
the next row's locations still represent, keeps `MachRel` with the same Mach state, when the next
row's instance starts at the same op. -/
theorem machRel_advance (rel : MachRel arch abi prog cert bootSp s t)
    (hfc : cert.funcs s.func = some fc) {regs' : RegFile}
    (opAt : fc.opAt (t.frame.point.pc + 1) = fc.opAt t.frame.point.pc)
    (vals : ValsRel fc regs' (fc.loc (t.frame.point.pc + 1)) (vlocWord arch s)
      (heapView arch prog s))
    (typed : SsaSym.RegsTyped fc.fn fc.entry regs') :
    MachRel arch abi prog cert bootSp s (t.advance.withRegs regs') := by
  obtain ⟨fc', hfc', hmod, hop, henv, -, -⟩ := rel.here
  obtain rfl : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  have hop' : fc'.opAt (t.advance.withRegs regs').frame.point.pc = some s.m.pc := by
    show fc'.opAt (t.frame.point.pc + 1) = _
    rw [opAt]; exact hop
  exact { rel with here := ⟨fc', hfc, hmod, hop', henv, vals, typed⟩ }

/-- Reading an SSA value after writing another one's slot. -/
theorem read_write_operand (entry : List ssa.ValId) (regs : RegFile) (id d : ssa.ValId)
    (v : FullVal) :
    (operand entry id).read (regs.write (slot entry d) v) =
      if id = d then some v else (operand entry id).read regs := by
  by_cases h : id = d
  · subst h; simp [operand, Operand.read, RegFile.write]
  · have ne : slot entry d ≠ slot entry id := fun e => h (slot_injective entry e).symm
    simp [operand, Operand.read, RegFile.write, ne, h]

/-- The lowering of a constant row (shape only). -/
private theorem lowered_atom {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Opt.Extracted.CoreToFullSsa.Link} {d : ssa.ValId} {a : Std.U32} :
    instr f base entry (.ConstAtom d a) link =
      some (.prim ⟨.move, [.constant (.atom a.val)], [slot entry d], none⟩) := rfl

private theorem lowered_nil {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Opt.Extracted.CoreToFullSsa.Link} {d : ssa.ValId} :
    instr f base entry (.ConstNil d) link =
      some (.prim ⟨.move, [.constant .nil], [slot entry d], none⟩) := rfl

private theorem lowered_i64 {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Opt.Extracted.CoreToFullSsa.Link} {d : ssa.ValId} {n : Std.I64}
    (ty : f.val_types.val[d.val]? = some .I64) :
    instr f base entry (.ConstSmall d n) link =
      some (.prim ⟨.move, [.constant (.i64 (Int64.ofInt n.val))], [slot entry d], none⟩) := by
  have small : (coreLowering% smallValue) f d n.val = some (.i64 (Int64.ofInt n.val)) := by
    change (match f.val_types.val[d.val]? with
      | some .Term => some (FullVal.int n.val)
      | some .I64 => some (FullVal.i64 (Int64.ofInt n.val))
      | some .Bool => if n.val = 0 then some (.bool false) else if n.val = 1 then some (.bool true)
          else none
      | _ => none) = _
    rw [ty]
  change ((coreLowering% smallValue) f d n.val).bind
    (fun value => some ((coreLowering% operation) entry .move d [.constant value] none)) = _
  rw [small]
  rfl

theorem int64_ofInt_toInt (n : Int) : Int64.ofInt (BitVec.ofInt 64 n).toInt = Int64.ofInt n := by
  apply Int64.toBitVec_inj.mp
  first
    | rw [Int64.toBitVec_ofInt, Int64.toBitVec_ofInt, BitVec.ofInt_toInt]
    | (simp only [Int64.toBitVec_ofInt]
       apply BitVec.eq_of_toNat_eq
       simp [BitVec.toNat_ofInt, Int.bmod_emod])

/-- The step of a lowered `move` row. -/
theorem step_move (runtime : Runtime W) (code : Program) (t : FullMachine.State W) {v : FullVal}
    {dst : Nat}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.prim ⟨.move, [.constant v], [dst], none⟩)) :
    FullSsa.step runtime code t = .next [] (t.advance.withRegs (t.frame.regs.write dst v)) := by
  simp only [FullSsa.step, State.currentModule, row]
  rfl

/-- The step of a lowered `Line` row. -/
theorem step_discard (runtime : Runtime W) (code : Program) (t : FullMachine.State W)
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.prim ⟨.discard, [.constant .nil], [], none⟩)) :
    FullSsa.step runtime code t = .next [] (t.advance.withRegs t.frame.regs) := by
  simp only [FullSsa.step, State.currentModule, row]
  rfl

/-- **`line`.** No code: the source steps over the row without events and `MachRel` holds with
the same Mach state. -/
theorem silent_line (runtime : Runtime W) (code : Program)
    (rel : MachRel arch abi prog cert bootSp s t) (hfc : cert.funcs s.func = some fc)
    {n : Std.U32} {link : Opt.Extracted.CoreToFullSsa.Link} {blk : Block}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? = some blk)
    (lowered : instr fc.fn fc.base fc.entry (.Line n) link = some blk)
    (ok : SilentRowOk fc t.frame.point.pc (.Line n)) :
    FullSsa.step runtime code t = .next [] (t.advance.withRegs t.frame.regs) ∧
      MachRel arch abi prog cert bootSp s (t.advance.withRegs t.frame.regs) := by
  have shape : blk = .prim ⟨.discard, [.constant .nil], [], none⟩ :=
    (Option.some.inj lowered).symm
  subst shape
  refine ⟨step_discard runtime code t row, machRel_advance rel hfc ok.empty ?_ ?_⟩
  · obtain ⟨fc', hfc', -, -, -, vals, -⟩ := rel.here
    obtain rfl : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
    intro id x l read hl
    exact vals id x l read (ok.keep id l (by simp [instrDests]) hl)
  · obtain ⟨fc', hfc', -, -, -, -, typed⟩ := rel.here
    obtain rfl : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
    exact typed

/-- A constant row's lowering: one `move` of a value of the destination's type, which `ENC c`
represents at that type in every heap view. -/
theorem const_cases {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Opt.Extracted.CoreToFullSsa.Link} {sigs : SsaSym.Sigs} {d : ssa.ValId}
    {ins : ssa.SsaInstr} {blk : Block}
    (kind : (∃ n, ins = .ConstSmall d n) ∨ (∃ a, ins = .ConstAtom d a) ∨ ins = .ConstNil d)
    (typedRow : SsaSym.RowTyped sigs f ins) (lowered : instr f base entry ins link = some blk) :
    ∃ v, blk = .prim ⟨.move, [.constant v], [slot entry d], none⟩ ∧ SsaSym.TypedVal f d v ∧
      ∀ w, ImmFor f ins w → ∃ ty, SsaSym.TyIs f d ty ∧ ∀ h, LaneRepr h ty w v := by
  rcases kind with ⟨n, rfl⟩ | ⟨a, rfl⟩ | rfl
  · obtain ⟨ty, intLike, hty⟩ := typedRow
    rcases intLike with rfl | rfl
    · rw [instr_term_small hty] at lowered
      refine ⟨_, (Option.some.inj lowered).symm, ⟨.Term, hty, trivial⟩, ?_⟩
      intro w imm
      rcases imm with ⟨_, fix, rfl⟩ | ⟨ty', _⟩
      · exact ⟨.Term, hty, fun _ => fullRepr_small fix⟩
      · have e := Option.some.inj ((show _ = _ from hty).symm.trans (show _ = _ from ty'))
        cases e
    · rw [lowered_i64 hty] at lowered
      refine ⟨_, (Option.some.inj lowered).symm, ⟨.I64, hty, trivial⟩, ?_⟩
      intro w imm
      rcases imm with ⟨ty', _, _⟩ | ⟨_, rfl⟩
      · have e := Option.some.inj ((show _ = _ from hty).symm.trans (show _ = _ from ty'))
        cases e
      · exact ⟨.I64, hty, fun _ => by simp only [LaneRepr, int64_ofInt_toInt]⟩
  · rw [lowered_atom] at lowered
    refine ⟨_, (Option.some.inj lowered).symm, ⟨.Term, typedRow, trivial⟩, ?_⟩
    rintro w ⟨small, rfl⟩
    exact ⟨.Term, typedRow, fun _ => fullRepr_atom small⟩
  · rw [lowered_nil] at lowered
    refine ⟨_, (Option.some.inj lowered).symm, ⟨.Term, typedRow, trivial⟩, ?_⟩
    rintro w rfl
    exact ⟨.Term, typedRow, fun _ => fullRepr_nil⟩

/-- **`const`** (`ConstSmall` in the `Term` / `I64` lanes, `ConstAtom`, `ConstNil`). No code: the
source writes the constant without events, and `MachRel` holds with the same Mach state, the
destination being `ENC c` or not located. -/
theorem silent_const (runtime : Runtime W) (code : Program)
    (rel : MachRel arch abi prog cert bootSp s t) (hfc : cert.funcs s.func = some fc)
    {sigs : SsaSym.Sigs} {d : ssa.ValId} {ins : ssa.SsaInstr}
    (kind : (∃ n, ins = .ConstSmall d n) ∨ (∃ a, ins = .ConstAtom d a) ∨ ins = .ConstNil d)
    (typedRow : SsaSym.RowTyped sigs fc.fn ins)
    {link : Opt.Extracted.CoreToFullSsa.Link} {blk : Block}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? = some blk)
    (lowered : instr fc.fn fc.base fc.entry ins link = some blk)
    (ok : SilentRowOk fc t.frame.point.pc ins) :
    ∃ v, FullSsa.step runtime code t =
        .next [] (t.advance.withRegs (t.frame.regs.write (slot fc.entry d) v)) ∧
      MachRel arch abi prog cert bootSp s
        (t.advance.withRegs (t.frame.regs.write (slot fc.entry d) v)) := by
  obtain ⟨v, shape, typedV, immRepr⟩ := const_cases kind typedRow lowered
  subst shape
  have dests : instrDests ins = [d] := by
    rcases kind with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> rfl
  obtain ⟨fc', hfc', -, -, -, vals, typed⟩ := rel.here
  obtain rfl : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  refine ⟨v, step_move runtime code t row, machRel_advance rel hfc ok.empty ?_ ?_⟩
  · intro id x l read hl
    rw [read_write_operand] at read
    by_cases same : id = d
    · subst d
      rw [if_pos rfl] at read
      rw [← Option.some.inj read]
      obtain ⟨w, rfl, imm⟩ := ok.imm id (by simp [dests]) l hl
      obtain ⟨ty, hty, lane⟩ := immRepr w imm
      exact ⟨ty, hty, lane _⟩
    · rw [if_neg same] at read
      exact vals id x l read (ok.keep id l (by simp [dests, same]) hl)
  · intro id x read
    rw [read_write_operand] at read
    by_cases same : id = d
    · subst d
      rw [if_pos rfl] at read
      rw [← Option.some.inj read]
      exact typedV
    · rw [if_neg same] at read
      exact typed id x read

end BeamcProofs.Sim.F0

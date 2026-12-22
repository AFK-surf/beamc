/-
# F0 templates: `const_lit` (a pointer literal's address)

Certificate row `lit_row` (`crates/beamc-core/src/mach_verify/cert.rs`, `LitRowOk`): a run of
moves, then `LeaSym d (Literal lit)` into a general register that is not pinned, and the next row
right after it, where `dst` (if located) is in `d` and every other value the next row locates is where the
moves put it from this row's location, not in `d`. The literal is a pointer literal of covered
kinds (`lit_admitted`: reasons 78, 81, 82, 83, 89; `LitKindsCovered`, B3's `Top/LitRepr.lean`).

`LeaSym d (Literal lit)` writes the function constant `env.syms (.Literal lit)`
(`MachToIsa.lean`, `MachStep.leaSym`); on the headline that constant is the linked address of
`beamc_lit_<lit>` (`x86SymAddrD`, TCB-LINK).

**Lemma** (`const_lit`): from `MachRel s t` at such a row, the source writes the linked literal
(`move` of `link.literal lit`) with no event, and the Mach state runs the moves and the `LeaSym`
(at least one step) to the next row's boundary, where `MachRel` holds.

**Named premise** `litRepr`: the constant `env.syms (.Literal lit)` represents the linked literal
in the current heap view. On the headline it is B3's `LitWordRepr` (LIT-VALUE-FROM-VERIFY (1),
`Top/LitValue.lean` `litWordRepr_of_check`), whose `link.literal` is
`(literalTable p)[lit]?.join` (`programLink`).
-/
import BeamcProofs.Sim.F0.Jump
import BeamcProofs.Sim.F0.Silent

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot slot_injective blockPc instr instrExt
  callEdge rawFailure instr_literal_shape)
open MachEv MachRel

variable {W : Type}

/-- **The certificate of a `ConstLiteral dst lit` row** at `pc` of function `g`.

A hand-written Lean mirror of the trusted checker's `lit_row` (`cert.rs`). -/
structure LitRowOk (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) (fc : FuncCert) (pc : Nat)
    (dst : ssa.ValId) (lit : Nat) : Prop where
  ops : ∃ ops k moves, ∃ d : Std.U8, prog.funcs[g]? = some ops ∧ fc.opAt pc = some k ∧
    (∀ i (h : i < moves.length), ops[k + i]? = some moves[i]) ∧
    MovesOk arch abi prog g moves ∧
    (∃ n : Std.U32, n.val = lit ∧ ops[k + moves.length]? = some (.LeaSym d (.Literal n))) ∧
    IsGpr d ∧ d.val ∉ pinned arch ∧
    fc.opAt (pc + 1) = some (k + moves.length + 1) ∧
    (∀ l, fc.loc (pc + 1) dst = some l → l = .at (.reg d.val)) ∧
    ∀ id l', id ≠ dst → fc.loc (pc + 1) id = some l' →
      SrcOk arch abi prog g (Src.ofVLoc l') ∧ Src.ofVLoc l' ≠ .reg d.val ∧
      ∃ l, movesSrc arch moves (Src.ofVLoc l') = Src.ofVLoc l ∧ fc.loc pc id = some l

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-- A register write leaves every other register's word, and the words of the slots (SP kept). -/
theorem srcWord_set_ne {m : MState} {r : Nat} {v : BitVec 64} {l : Src}
    (ne : l ≠ .reg r) (sp : arch.spReg ≠ r) (ctx : arch.ctxReg ≠ r) :
    srcWord arch (m.set r v).adv l = srcWord arch m l := by
  cases l with
  | reg r' =>
    have : r' ≠ r := fun e => ne (by rw [e])
    simp [srcWord, MState.set, MState.adv, Function.update_of_ne this]
  | slot o => simp [srcWord, MState.set, MState.adv, Function.update_of_ne sp]
  | ctxw o => simp [srcWord, MState.set, MState.adv, Function.update_of_ne ctx]
  | xw o => simp [srcWord, MState.set, MState.adv, Function.update_of_ne ctx]
  | imm w => rfl
  | none => rfl

/-- **`const_lit`.** The source moves the linked literal into `dst` without events; the Mach
state runs the moves and the `LeaSym` (a first step, then the rest) to the next row's boundary,
and `MachRel` holds there. -/
theorem const_lit (runtime : Runtime W) (code : Program) {tbl : AbiTable W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert runtime bootSp s t)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = [])
    {dst : ssa.ValId} {lit : Std.U32} (ok : LitRowOk arch abi prog s.func fc t.frame.point.pc dst lit.val)
    {names : Opt.Extracted.CoreToFullSsa.ExtCtx} {link : Opt.Extracted.CoreToFullSsa.Link}
    {resume : Option Edge} {blk : Block}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? = some blk)
    (lowered : instrExt names fc.fn fc.base fc.entry (.ConstLiteral dst lit) link resume = some blk)
    (litRepr : ∀ v, link.literal lit.val = some v →
      FullRepr (heapView arch prog s) (s.m.env.syms (.Literal lit)) v)
    (litNotRaw : ∀ v, link.literal lit.val = some v → v.NotRaw) :
    ∃ v, FullSsa.step runtime code t =
        .next [] (t.advance.withRegs (t.frame.regs.write (slot fc.entry dst) v)) ∧
      ∃ s', (∃ s₁, MachEvStep arch abi prog tbl runtime s [] s₁ ∧
          Det arch abi prog tbl runtime s [] s₁ ∧ Run arch abi prog tbl runtime s₁ [] s') ∧
        MachRel arch abi prog cert runtime bootSp s'
          (t.advance.withRegs (t.frame.regs.write (slot fc.entry dst) v)) := by
  obtain ⟨ops, k, moves, d, hops, hk, laid, movesOk, ⟨n, hn, hlea⟩, gpr, notPinned, hnext, hdst,
    locs⟩ := ok.ops
  have en : n = lit := UScalar.eq_of_val_eq hn
  subst en
  obtain ⟨fc', hfc', -, hop, -, vals, typed⟩ := rel.here
  have efc : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  subst fc'
  obtain rfl : k = s.m.pc := Option.some.inj (hk.symm.trans hop)
  -- The source step: a `move` of the linked literal.
  have hinstr := lowered
  obtain ⟨tyTerm, v, hv', shape⟩ : fc.fn.val_types.val[dst.val]? = some .Term ∧
      ∃ v, link.literal n.val = some v ∧
        instr fc.fn fc.base fc.entry (.ConstLiteral dst n) link =
          some (.prim ⟨.move, [.constant v], [slot fc.entry dst], none⟩) := by
    cases hi : instr fc.fn fc.base fc.entry (.ConstLiteral dst n) link with
    | none =>
      unfold instrExt at hinstr
      simp [callEdge, hi] at hinstr
    | some actual =>
      obtain ⟨ty, v, hv, rfl⟩ := instr_literal_shape hi
      exact ⟨ty, v, hv, rfl⟩
  rw [instrExt_of_prim rfl rfl shape] at lowered
  obtain rfl := Option.some.inj lowered
  refine ⟨v, step_move runtime code t row, ?_⟩
  -- The Mach side: the moves, then the `LeaSym`.
  obtain ⟨m1, run1, pc1, env1, keep1, view1, untouched1, words1⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok moves s rel.running hops
      laid movesOk (machRel_moveEnv rel)
  have hlea1 : ops[m1.pc]? = some (.LeaSym d (.Literal n)) := by rw [pc1]; exact hlea
  let m2 : MState := (m1.set d.val (m1.env.syms (.Literal n))).adv
  have e2 : MachEvStep arch abi prog tbl runtime { s with m := m1 } [] { s with m := m2 } :=
    .localOp rel.running hops (.leaSym hlea1 gpr) (.of_mem rfl)
  have d2 : Det arch abi prog tbl runtime { s with m := m1 } [] { s with m := m2 } :=
    step_local' (s := { s with m := m1 }) pok rel.running hops (.leaSym hlea1 gpr)
      (wkAt_ops (s := { s with m := m1 }) hops hlea1 (by simp [Quiet]))
  have run : Run arch abi prog tbl runtime s [] { s with m := m2 } := by
    simpa only [List.nil_append] using run1.trans (Run.single e2 d2)
  have first : ∃ s₁, MachEvStep arch abi prog tbl runtime s [] s₁ ∧
      Det arch abi prog tbl runtime s [] s₁ ∧ Run arch abi prog tbl runtime s₁ [] { s with m := m2 } := by
    have ne : m2.pc ≠ s.m.pc := by
      show m1.pc + 1 ≠ s.m.pc; rw [pc1]; omega
    exact Run.first_step run (state_m_ne ne)
  have spP : arch.spReg ∈ pinned arch := by simp [pinned]
  have ctxP : arch.ctxReg ∈ pinned arch := by simp [pinned]
  have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
  have neq : ∀ r ∈ pinned arch, r ≠ d.val := fun r hr e => notPinned (e ▸ hr)
  have keep2 : ∀ r ∈ pinned arch, m2.regs r = s.m.regs r := by
    intro r hr
    show Function.update m1.regs d.val _ r = _
    rw [Function.update_of_ne (neq r hr)]; exact keep1 r hr
  have view2 : heapView arch prog { s with m := m2 } = heapView arch prog s := by
    rw [show heapView arch prog { s with m := m2 } = heapView arch prog { s with m := m1 } from
      heapView_eq rfl (by
        show Function.update m1.regs d.val _ arch.heapReg = _
        rw [Function.update_of_ne (neq _ heapP)]) rfl]
    exact view1
  have env2 : m2.env = s.m.env := env1
  have dWord : m2.regs d.val = s.m.env.syms (.Literal n) := by
    show Function.update m1.regs d.val _ d.val = _
    rw [Function.update_self, env1]
  refine ⟨{ s with m := m2 }, first, ?_⟩
  apply machRel_after (t' := t.advance.withRegs (t.frame.regs.write (slot fc.entry dst) v))
    archOk abiOk fits rel top hfc keep2 untouched1 view2 env2 rfl rfl rfl rfl rfl rfl
  · show fc.opAt (t.frame.point.pc + 1) = some m2.pc
    rw [hnext]; show _ = some (m1.pc + 1); rw [pc1]
  · intro id x l' read hl'
    change fc.loc (t.frame.point.pc + 1) id = some l' at hl'
    change (operand fc.entry id).read (t.frame.regs.write (slot fc.entry dst) v) = some x at read
    rw [read_write_operand] at read
    by_cases same : id = dst
    · subst id
      rw [if_pos rfl] at read
      obtain rfl := Option.some.inj read
      obtain rfl := hdst _ hl'
      refine ⟨.Term, tyTerm, ?_⟩
      show FullRepr _ (m2.regs d.val) _
      rw [dWord]
      exact litRepr _ hv'
    · rw [if_neg same] at read
      obtain ⟨srcOk, notD, l, hsrc, hl⟩ := locs id l' same hl'
      have word : vlocWord arch { s with m := m2 } l' = vlocWord arch s l := by
        rw [← srcWord_ofVLoc, ← srcWord_ofVLoc]
        show srcWord arch m2 _ = _
        rw [srcWord_set_ne notD (neq _ spP) (neq _ ctxP),
          words1 _ srcOk (by rw [hsrc]; exact ofVLoc_ne_none l), hsrc]
      rw [word]
      exact vals id x l read hl
  · intro id x read
    change (operand fc.entry id).read (t.frame.regs.write (slot fc.entry dst) v) = some x at read
    rw [read_write_operand] at read
    by_cases same : id = dst
    · subst id
      rw [if_pos rfl] at read
      obtain rfl := Option.some.inj read
      obtain ⟨ni, nf⟩ := litNotRaw _ hv'
      refine ⟨.Term, tyTerm, ?_⟩
      cases v <;> first | exact absurd rfl (ni _) | exact absurd rfl (nf _) | exact trivial
    · rw [if_neg same] at read
      exact typed id x read

end BeamcProofs.Sim.F0

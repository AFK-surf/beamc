/-
# F0 templates: `cons_get` (`ConsHead` / `ConsTail`)

Certificate row `cons_row` (`crates/beamc-core/src/mach_verify/cert.rs`, `ConsRowOk`): a run of
moves, then `Load d, [b, off]` with `b` holding the list after the moves and `off` the cell word's
offset from the tagged list pointer (`-1` for the head, `7` for the tail), `d` a general register
that is not pinned, and the next row right after it, where `dst` (if located) is in `d` and every
other value the next row locates is where the moves put it, not in `d`.

**Lemma** (`cons_get`): from `MachRel s t` at such a row, in a state whose heap outside the young
generation is in memory (`OffInMem`, the hop's `HopInv`), the source reads the list's head (tail)
with no event, and the Mach state runs the moves and the load to the next row's boundary, where
`MachRel` holds. The list is a cons: the source would be stuck otherwise (`SafeFrom`).
-/
import BeamcProofs.Sim.F0.ConstLit
import BeamcProofs.Sim.F0.HopInv

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot slot_injective blockPc instr instrExt
  callEdge rawFailure)
open MachEv MachRel

variable {W : Type}

/-- The cell word's offset from the tagged list pointer: the head (`tail = false`) at `-1`, the tail
at `7` (`cert.rs` `cons_off`). -/
def consOff (tail : Bool) : Int := if tail then 7 else -1

/-- **The certificate of a `ConsHead` / `ConsTail { dst, list }` row** at `pc` of function `g`.

A hand-written Lean mirror of the trusted checker's `cons_row` (`cert.rs`). -/
structure ConsRowOk (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) (fc : FuncCert) (pc : Nat)
    (dst list : ssa.ValId) (tail : Bool) : Prop where
  ops : ∃ ops k moves, ∃ (d b : Std.U8) (off : Std.I32), prog.funcs[g]? = some ops ∧
    fc.opAt pc = some k ∧
    (∀ i (h : i < moves.length), ops[k + i]? = some moves[i]) ∧
    MovesOk arch abi prog g moves ∧
    ops[k + moves.length]? = some (.Load d b off) ∧ off.val = consOff tail ∧
    IsGpr d ∧ IsGpr b ∧ d.val ∉ pinned arch ∧ SrcOk arch abi prog g (.reg b.val) ∧
    fc.opAt (pc + 1) = some (k + moves.length + 1) ∧
    (∃ l, fc.loc pc list = some l ∧ movesSrc arch moves (.reg b.val) = Src.ofVLoc l) ∧
    fc.fn.val_types.val[dst.val]? = some .Term ∧
    (∀ l, fc.loc (pc + 1) dst = some l → l = .at (.reg d.val)) ∧
    ∀ id l', id ≠ dst → fc.loc (pc + 1) id = some l' →
      SrcOk arch abi prog g (Src.ofVLoc l') ∧ Src.ofVLoc l' ≠ .reg d.val ∧
      ∃ l, movesSrc arch moves (Src.ofVLoc l') = Src.ofVLoc l ∧ fc.loc pc id = some l

/-- The cons cell primitive of a row. -/
def consPrim (tail : Bool) : Prim := if tail then .consTail else .consHead

/-- The cell word a row reads. -/
def consPart (tail : Bool) (hv tv : FullVal) : FullVal := if tail then tv else hv

/-- A representation never stands for a raw machine word. -/
theorem FullRepr.notRaw {h : HeapView} {w : BitVec 64} {v : FullVal} (r : FullRepr h w v) :
    v.NotRaw := by
  refine ⟨fun n e => ?_, fun b e => ?_⟩ <;> subst e <;> cases r <;>
    first
    | (rename_i hl; cases hl; done)
    | (rename_i hl; obtain ⟨old, -, e⟩ := hl; cases old <;> simp [FullVal.ofVal] at e)

/-- A stable word of the heap view is the machine word there, in a state whose heap outside the
young generation is in memory. -/
theorem heapView_words {arch : Arch} {prog : Prog} {s : MachEv.State W} (inMem : OffInMem prog s)
    {a : Nat} {x : UInt64} (h : (heapView arch prog s).stable a = some x) :
    Memory.words s.m.mem a = some x := by
  unfold heapView at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · exact h
    · exact inMem a x h

/-- The machine word at a stable address. -/
theorem read64_of_words {m : Memory} {a : Nat} {x : UInt64} (h : Memory.words m a = some x) :
    m.read64 (BitVec.ofNat 64 a) = BitVec.ofNat 64 x.toNat := by
  unfold Memory.words at h
  split at h
  · have e := Option.some.inj h
    subst e
    apply BitVec.eq_of_toNat_eq
    simp
  · cases h

/-- **The step of a safe cons row**: the list is a cons, and the source writes its head (tail). -/
theorem step_cons {runtime : Runtime W} {code : Program} {t : FullMachine.State W} {tail : Bool}
    {op : Operand} {dst : Nat}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.prim ⟨consPrim tail, [op], [dst], none⟩))
    (safe : FullSsa.step runtime code t ≠ .stuck) :
    ∃ hv tv, op.read t.frame.regs = some (.cons hv tv) ∧
      FullSsa.step runtime code t =
        .next [] (t.advance.withRegs (t.frame.regs.write dst (consPart tail hv tv))) := by
  cases hr : op.read t.frame.regs with
  | none =>
    exact (safe (by
      simp only [FullSsa.step, State.currentModule, row, FullSsa.exec, FullSsa.execPrim,
        List.mapM_cons, List.mapM_nil, hr]; rfl)).elim
  | some x =>
    cases x with
    | cons hv tv =>
      refine ⟨hv, tv, rfl, ?_⟩
      cases tail <;>
        simp [FullSsa.step, State.currentModule, row, FullSsa.exec, FullSsa.execPrim, hr,
          consPrim, consPart, Prim.eval, bindResults] <;> rfl
    | _ =>
      exact (safe (by
        cases tail <;>
          simp [FullSsa.step, State.currentModule, row, FullSsa.exec, FullSsa.execPrim, hr,
            consPrim, Prim.eval])).elim

/-- The cell word's address: the tagged list pointer plus the sign-extended offset. -/
theorem consAddr {p : Nat} {off : Std.I32} {tail : Bool} (hoff : off.val = consOff tail) :
    BitVec.ofNat 64 (p + 1) + off.bv.signExtend 64 = BitVec.ofNat 64 (if tail then p + 8 else p) := by
  have hn : (off.bv.signExtend 64).toNat = if tail then 7 else 2 ^ 64 - 1 := by
    rw [BitVec.toNat_signExtend]
    cases tail
    · have hb : off.bv = (-1 : BitVec 32) := BitVec.eq_of_toInt_eq (by
        rw [show off.bv.toInt = off.val from rfl, hoff]; first | rfl | decide)
      rw [hb]; first | rfl | decide
    · have hb : off.bv = (7 : BitVec 32) := BitVec.eq_of_toInt_eq (by
        rw [show off.bv.toInt = off.val from rfl, hoff]; first | rfl | decide)
      rw [hb]; first | rfl | decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hn, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  cases tail <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-- **`cons_get`.** The source reads the list's head (tail) into `dst` without events; the Mach
state runs the moves and the load (a first step, then the rest) to the next row's boundary, and
`MachRel` holds there. -/
theorem cons_get (runtime : Runtime W) (code : Program) {tbl : AbiTable W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert runtime bootSp s t)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = []) (inv : HopInv abi prog s)
    {dst list : ssa.ValId} {tail : Bool}
    (ok : ConsRowOk arch abi prog s.func fc t.frame.point.pc dst list tail)
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.prim ⟨consPrim tail, [operand fc.entry list], [slot fc.entry dst], none⟩))
    (safe : FullSsa.step runtime code t ≠ .stuck) :
    ∃ v, FullSsa.step runtime code t =
        .next [] (t.advance.withRegs (t.frame.regs.write (slot fc.entry dst) v)) ∧
      ∃ s', (∃ s₁, MachEvStep arch abi prog tbl runtime s [] s₁ ∧
          Det arch abi prog tbl runtime s [] s₁ ∧ Run arch abi prog tbl runtime s₁ [] s') ∧
        MachRel arch abi prog cert runtime bootSp s'
          (t.advance.withRegs (t.frame.regs.write (slot fc.entry dst) v)) := by
  obtain ⟨ops, k, moves, d, b, off, hops, hk, laid, movesOk, hload, hoff, gprD, gprB, notPinned,
    srcB, hnext, ⟨lList, hlList, hbase⟩, tyDst, hdst, locs⟩ := ok.ops
  obtain ⟨fc', hfc', -, hop, -, vals, typed⟩ := rel.here
  have efc : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  subst fc'
  obtain rfl : k = s.m.pc := Option.some.inj (hk.symm.trans hop)
  -- The source step: the list is a cons, its head (tail) is written.
  obtain ⟨hv', tv', hread, step⟩ := step_cons row safe
  refine ⟨consPart tail hv' tv', step, ?_⟩
  -- The list's word represents the cons.
  obtain ⟨tyL, -, reprL0⟩ := vals list (.cons hv' tv') lList hread hlList
  have reprL : FullRepr (heapView arch prog s) (vlocWord arch s lList) (.cons hv' tv') := by
    cases tyL
    case Term => exact reprL0
    all_goals (exfalso; revert reprL0; simp [LaneRepr])
  -- The Mach side: the moves, then the load.
  obtain ⟨m1, run1, pc1, env1, keep1, view1, untouched1, words1⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok moves s rel.running hops
      laid movesOk (machRel_moveEnv rel)
  have inv1 : HopInv abi prog ({ s with m := m1 } : MachEv.State W) := HopInv.run run1 inv
  have hload1 : ops[m1.pc]? = some (.Load d b off) := by rw [pc1]; exact hload
  let m2 : MState := (m1.load64 d.val b.val off).adv
  have e2 : MachEvStep arch abi prog tbl runtime { s with m := m1 } [] { s with m := m2 } :=
    .localOp rel.running hops (.load hload1 gprD gprB) (.of_mem rfl)
  have d2 : Det arch abi prog tbl runtime { s with m := m1 } [] { s with m := m2 } :=
    step_local' (s := { s with m := m1 }) pok rel.running hops (.load hload1 gprD gprB)
      (wkAt_ops (s := { s with m := m1 }) hops hload1 (by simp [Quiet]))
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
  -- The base register holds the list's word after the moves.
  have baseWord : m1.regs b.val = vlocWord arch s lList := by
    have := words1 (.reg b.val) srcB (by rw [hbase]; exact ofVLoc_ne_none lList)
    rw [hbase] at this
    rw [← srcWord_ofVLoc]
    simpa [srcWord] using this
  -- The loaded word: the cell word of the cons, read from memory (`OffInMem`).
  have cellWord : ∃ w : UInt64, m2.regs d.val = BitVec.ofNat 64 w.toNat ∧
      FullRepr (heapView arch prog s) (BitVec.ofNat 64 w.toNat) (consPart tail hv' tv') := by
    generalize hwd : vlocWord arch s lList = wd at reprL baseWord
    cases reprL with
    | legacy _ hc => simp [isCell] at hc
    | entity _ _ e => cases e
    | cons al lt hhw htw rh rt =>
      rename_i p hw tw
      have view1' : heapView arch prog ({ s with m := m1 } : MachEv.State W) = heapView arch prog s := view1
      have wordL : BitVec.ofNat 64 (p + 1) = BitVec.ofNat 64 (p + 1) := rfl
      have addr : m1.addr b.val off = BitVec.ofNat 64 (if tail then p + 8 else p) := by
        unfold MState.addr
        rw [baseWord]
        exact consAddr hoff
      cases tail
      · refine ⟨hw, ?_, rh⟩
        show Function.update m1.regs d.val _ d.val = _
        rw [Function.update_self]
        show m1.mem.read64 (m1.addr b.val off) = _
        rw [addr]
        have w := heapView_words inv1.1 (by rw [view1']; exact hhw)
        exact read64_of_words w
      · refine ⟨tw, ?_, rt⟩
        show Function.update m1.regs d.val _ d.val = _
        rw [Function.update_self]
        show m1.mem.read64 (m1.addr b.val off) = _
        rw [addr]
        have w := heapView_words inv1.1 (by rw [view1']; exact htw)
        exact read64_of_words w
  obtain ⟨w, hw, reprW⟩ := cellWord
  refine ⟨{ s with m := m2 }, first, ?_⟩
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
  have untouched2 : ∀ a, Untouched arch abi prog s a → m2.mem.read64 a = s.m.mem.read64 a :=
    untouched1
  apply machRel_after (t' := t.advance.withRegs (t.frame.regs.write (slot fc.entry dst) (consPart tail hv' tv')))
    archOk abiOk fits rel top hfc keep2 untouched2 view2 env2 rfl rfl rfl rfl rfl rfl
  · show fc.opAt (t.frame.point.pc + 1) = some m2.pc
    rw [hnext]; show _ = some (m1.pc + 1); rw [pc1]
  · intro id x l' read hl'
    change fc.loc (t.frame.point.pc + 1) id = some l' at hl'
    change (operand fc.entry id).read (t.frame.regs.write (slot fc.entry dst) _) = some x at read
    rw [read_write_operand] at read
    by_cases same : id = dst
    · subst id
      rw [if_pos rfl] at read
      obtain rfl := Option.some.inj read
      obtain rfl := hdst _ hl'
      refine ⟨.Term, tyDst, ?_⟩
      show FullRepr _ (m2.regs d.val) _
      rw [hw]
      exact reprW
    · rw [if_neg same] at read
      obtain ⟨srcOk, notD, l, hsrc, hl⟩ := locs id l' same hl'
      have word : vlocWord arch { s with m := m2 } l' = vlocWord arch s l := by
        rw [← srcWord_ofVLoc, ← srcWord_ofVLoc]
        show srcWord arch (m1.set d.val (m1.mem.read64 (m1.addr b.val off))).adv _ = _
        rw [srcWord_set_ne notD (neq _ spP) (neq _ ctxP),
          words1 _ srcOk (by rw [hsrc]; exact ofVLoc_ne_none l), hsrc]
      rw [word]
      exact vals id x l read hl
  · intro id x read
    change (operand fc.entry id).read (t.frame.regs.write (slot fc.entry dst) _) = some x at read
    rw [read_write_operand] at read
    by_cases same : id = dst
    · subst id
      rw [if_pos rfl] at read
      obtain rfl := Option.some.inj read
      obtain ⟨ni, nf⟩ := FullRepr.notRaw reprW
      refine ⟨.Term, tyDst, ?_⟩
      cases h : consPart tail hv' tv' <;> rw [h] at ni nf <;>
        first | exact absurd rfl (ni _) | exact absurd rfl (nf _) | exact trivial
    · rw [if_neg same] at read
      exact typed id x read

end BeamcProofs.Sim.F0

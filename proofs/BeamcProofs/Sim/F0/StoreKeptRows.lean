/-
# Every boundary of the F0 hop keeps the heap-limit word at its next write and the boot return
address at its next top-level return (`hopR_kept`)

`MachEv.Guard`'s `StoreKept` (lead ruling 12-12 07:43, L1, and (α)) looks past `Label`s to the
first op that is not one (`nextNonLabel`): the first hop's block is `Label* op`. A flight whose
last step is a `Label` completes at a boundary whose next op is that boundary's; this file gives
`StoreKept` and `RetKept` (lead ruling 12-12 08:53) of every boundary (`HopR`) from `MachRel` and
the rows (`F0RowsT`), with no further premise.

At a boundary, the op at `nextNonLabel` is the first op of a row's instance (by the rows): a
covered move (`MoveOk`: `MovRR`, `MovRI`, `Load`, `Store`), the reductions' `AluRI`, a `Jmp`, a
`FrameExit` / `Ret`, a `CallRt`, a `CallFunc` or a `TailJmpFunc`. A silent row, an empty
reductions or jump row, or a jump row whose instance is one fall-through `Label`, leaves the op to
the next row's instance (smaller rank, or a later op). Only `Store` writes memory, and a covered
store keeps every word apart from the frame's slot area and the x registers (`moveEff_spec`), the
`ctx` heap-limit word among them (`untouched_ctx`).

The template classes: `line`, `const` (silent), `reds_check`, `jump`, `return`, `raise`,
`tail_mfa`, `tail_direct`.
-/
import BeamcProofs.Sim.F0.TailDirectRow

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open MachEv MachRel

variable {W : Type} {runtime : Runtime W} {arch : Arch} {abi : Abi} {prog : Prog} {s : MachEv.State W}

/-- An op that is neither a `Label`, nor writes memory, nor returns. -/
def PlainOp (op : mach.MachOp) : Prop :=
  (∀ l, op ≠ .Label l) ∧ (∀ r b off, op ≠ .Store r b off) ∧ (∀ rem, op ≠ .DivRem rem) ∧
    op ≠ .Ret ∧ ∀ r, op ≠ .TailJmpInd r

/-- The op at `j` of function `g`'s code, as a boundary's next op can be: past the end, a covered
move, a plain op, or the `Ret` of a frameless function. -/
def BoundaryOp (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) (ops : List mach.MachOp)
    (j : Nat) : Prop :=
  ops[j]? = none ∨ ∃ op, ops[j]? = some op ∧
    (MoveOk arch abi prog g op ∨ PlainOp op ∨ (op = .Ret ∧ prog.frameSize g = 0))

/-- A covered move is not a `Label`. -/
theorem moveOk_not_label {g : Nat} {op : mach.MachOp} (ok : MoveOk arch abi prog g op) :
    ∀ l, op ≠ .Label l := by
  intro l heq; subst heq; exact ok

/-- The next op from `k` when op `k` is not a `Label`. -/
theorem boundaryOp_at {g : Nat} {ops : List mach.MachOp} {k : Nat} {op : mach.MachOp}
    (h : ops[k]? = some op) (nl : ∀ l, op ≠ .Label l)
    (P : MoveOk arch abi prog g op ∨ PlainOp op ∨ (op = .Ret ∧ prog.frameSize g = 0)) :
    BoundaryOp arch abi prog g ops (nextNonLabel ops k) := by
  rw [nextNonLabel_of_not_label h nl]
  exact .inr ⟨op, h, P⟩

/-- A load of the `x_extra` pointer is a plain op. -/
theorem xptr_plain {op : mach.MachOp} {d : Nat} (h : XPtrLoad arch op d) : PlainOp op := by
  cases op <;> simp only [XPtrLoad] at h
  simp [PlainOp]

/-- The moves of a row, then (when there are none) an op that is plain or a frameless `Ret`. -/
theorem boundaryOp_moves {g : Nat} {ops moves : List mach.MachOp} {k : Nat}
    (laid : ∀ i (h : i < moves.length), ops[k + i]? = some moves[i])
    (movesOk : MovesOk arch abi prog g moves)
    (empty : moves = [] → ∃ op, ops[k]? = some op ∧ (PlainOp op ∨ (op = .Ret ∧ prog.frameSize g = 0))) :
    BoundaryOp arch abi prog g ops (nextNonLabel ops k) := by
  cases moves with
  | nil =>
    obtain ⟨op, h, P⟩ := empty rfl
    have nl : ∀ l, op ≠ .Label l := by
      rcases P with P | ⟨rfl, -⟩
      · exact P.1
      · simp
    exact boundaryOp_at h nl (.inr P)
  | cons m0 rest =>
    have h0 : ops[k]? = some m0 := by
      have h := laid 0 (by simp)
      rw [Nat.add_zero] at h
      exact h
    cases movesOk with
    | one ok0 _ => exact boundaryOp_at h0 (moveOk_not_label ok0) (.inl ok0)
    | ptr p _ => exact boundaryOp_at h0 (xptr_plain p).1 (.inr (.inl (xptr_plain p)))
    | pair p _ _ => exact boundaryOp_at h0 (xptr_plain p).1 (.inr (.inl (xptr_plain p)))

/-- The op at the start of a frame exit (`ExitOps`): `FrameExit`, or the closing op itself when
the frame is empty. -/
theorem exit_op {ops : List mach.MachOp} {g k kRet : Nat} {op : mach.MachOp}
    (exit : ExitOps prog g ops k kRet) (hret : ops[kRet]? = some op)
    (P : PlainOp op ∨ (op = .Ret ∧ prog.frameSize g = 0) ∨ op = .Ret) :
    ∃ op', ops[k]? = some op' ∧ (PlainOp op' ∨ (op' = .Ret ∧ prog.frameSize g = 0)) := by
  rcases exit with ⟨h0, rfl⟩ | ⟨-, fr, -, hfe, -⟩
  · refine ⟨op, hret, ?_⟩
    rcases P with P | P | rfl
    · exact .inl P
    · exact .inr P
    · exact .inr ⟨rfl, h0⟩
  · exact ⟨_, hfe, .inl (by simp [PlainOp])⟩

/-- **The boot return address at a frameless boundary of the entry activation.** -/
theorem machRel_raOf_frameless {cert : Cert} {bootSp : BitVec 64} {t : FullMachine.State W}
    (archOk : ArchOk arch) (rel : MachRel arch abi prog cert runtime bootSp s t) (top : s.frames = [])
    (hf0 : prog.frameSize s.func = 0) : raOf arch s.m = prog.entryRet := by
  have env := machRel_moveEnv rel
  obtain ⟨spf, lof⟩ := machRel_spFrame rel
  obtain ⟨aligned, _, top', _⟩ := rel.entry
  have elt := (entrySpAt s bootSp 0).isLt
  have ra0 : s.read (raLoc arch prog s bootSp 0) = prog.entryRet := by
    rw [rel.ras 0 (Nat.zero_le _)]
    simp [retAddrAt, top]
  have spE : s.m.regs arch.spReg = entrySpAt s bootSp 0 :=
    BitVec.eq_of_toNat_eq (by rw [hf0] at spf; omega)
  rcases archOk.ra with ⟨hra, hlr, hpush⟩ | ⟨r, slot, hra, hlr, -, -, -, -, -, -, -⟩
  · have loc : raLoc arch prog s bootSp 0 = .slot (entrySpAt s bootSp 0) := by
      simp [raLoc, hra]
    rw [loc] at ra0
    simp only [raOf, hra, spE]
    exact ra0
  · have loc : raLoc arch prog s bootSp 0 = .reg r := by
      simp [raLoc, hra, hlr, calleeAt, hf0]
    rw [loc] at ra0
    simp only [raOf, hra]
    exact ra0

/-- **Every boundary of the hop keeps the heap-limit word at its next write and has the boot
return address at its next top-level return.** -/
theorem hopR_kept {tails : Prop} {cert : Cert} {p : ssa.SsaProgram}
    {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {code : FullSsa.Program}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {bootSp : BitVec 64} {runtime : Runtime W}
    (ok : HopOkT tails W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    {t : FullMachine.State W} (hr : HopR arch abi prog cert bootSp runtime code s t) :
    StoreKept abi prog s ∧ RetKept arch prog s := by
  obtain ⟨rel, -, -⟩ := hr
  obtain ⟨fc, hfc, -, hop, -⟩ := rel.here
  have env := machRel_moveEnv rel
  obtain ⟨rank, rows⟩ := ok.rows s.func fc hfc
  suffices key : ∀ ops, prog.funcs[s.func]? = some ops →
      BoundaryOp arch abi prog s.func ops (nextNonLabel ops s.m.pc) by
    refine ⟨fun ops hops => ?_, fun ops hops top hret => ?_⟩
    · rcases key ops hops with h | ⟨op, h, P⟩
      · exact writeKeptAt_none h
      · rcases P with mv | P | ⟨rfl, -⟩
        · by_cases isStore : ∃ r b off, op = .Store r b off
          · obtain ⟨r, b, off, rfl⟩ := isStore
            refine ⟨fun r' b' off' hst => ?_, fun rem hst => ?_⟩
            · rw [h] at hst; cases hst
              obtain ⟨-, -, -, -, untouched, -⟩ := moveEff_spec ok.archOk ok.abiOk ok.hv env mv
              exact untouched _ (untouched_ctx ok.abiOk env (f := .heapLimit) (fun _ h => by cases h))
            · rw [h] at hst; cases hst
          · exact writeKeptAt_of_op h (fun r b off heq => isStore ⟨r, b, off, heq⟩)
              (fun rem heq => by subst heq; exact mv)
        · exact writeKeptAt_of_op h P.2.1 P.2.2.1
        · exact writeKeptAt_of_op h (by simp) (by simp)
    · rcases key ops hops with h | ⟨op, h, P⟩
      · rw [h] at hret; rcases hret with hr | ⟨r, hr, -⟩ <;> cases hr
      · rw [h] at hret
        rcases P with mv | P | ⟨rfl, hf0⟩
        · rcases hret with hr | ⟨r, hr, -⟩ <;> cases hr <;> exact mv.elim
        · rcases hret with hr | ⟨r, hr, -⟩
          · cases hr; exact (P.2.2.2.1 rfl).elim
          · cases hr; exact (P.2.2.2.2 r rfl).elim
        · exact machRel_raOf_frameless ok.archOk rel top hf0
  intro ops hops
  have funcs : ∀ {ops' : List mach.MachOp}, prog.funcs[s.func]? = some ops' → ops = ops' :=
    fun h => by rw [hops] at h; cases h; rfl
  suffices key : ∀ n pc k, ops.length - k ≤ n → fc.opAt pc = some k →
      BoundaryOp arch abi prog s.func ops (nextNonLabel ops k) from key _ _ _ (Nat.le_refl _) hop
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro pc
  refine (measure rank).wf.induction pc (C := fun pc => ∀ k, ops.length - k ≤ n →
    fc.opAt pc = some k → BoundaryOp arch abi prog s.func ops (nextNonLabel ops k)) ?_
  intro pc ihr k hn hk
  have same : ∀ {pc'}, fc.opAt pc' = fc.opAt pc → rank pc' < rank pc →
      BoundaryOp arch abi prog s.func ops (nextNonLabel ops k) := fun h lt => ihr _ lt k hn (h.trans hk)
  rcases rows pc k hk with
    (⟨n', iat, sok, rk⟩ |
    ⟨d, ins, sigs, kind, typed, iat, sok, rk⟩ |
    ⟨cost, ops', moves, k', iat, rok, coldOk, rk⟩ |
    ⟨target, args, b, empty, tat, hb, jok, nodup, typedEdge, rk⟩ |
    ⟨vs, v, tat, hv, rok⟩ |
    ⟨tag, reason, cls0, tat, hc0, rok⟩ |
    ⟨m, f, args, tat, rok, f0, builtin⟩) |
    ⟨htails, callee, id, args, fc', hfc', tat, hl, boxed, rok⟩ |
    ⟨dst, lit, liat, lok, -⟩ |
    ⟨dst, list, tail, ciat, cok⟩ |
    ⟨val, cases, d, da, stat, swok⟩
  · exact same sok.empty rk
  · exact same sok.empty rk
  · -- `reds_check`
    obtain rfl := funcs rok.funcs
    obtain rfl : k = k' := (Option.some.inj (rok.start.symm.trans hk)).symm
    rcases rok.shape with ⟨next, -⟩ | ⟨reds, imm, cold, back, kc, -, -, halu, -⟩
    · by_cases ne : moves = []
      · subst ne
        simp only [List.length_nil, Nat.add_zero] at next
        exact same (next.trans hk.symm) (rk (next.trans hk.symm))
      · exact boundaryOp_moves rok.laid rok.movesOk (fun h => absurd h ne)
    · refine boundaryOp_moves rok.laid rok.movesOk (fun ne => ⟨.AluRI .Sub reds imm, ?_, .inl ?_⟩)
      · subst ne; simpa using halu
      · simp [PlainOp]
  · -- `jump`
    obtain ⟨ops', k', moves, kt, hops', hk', laid, movesOk, edge, hkt, hempty, hne, -⟩ := jok.ops
    obtain rfl := funcs hops'
    obtain rfl : k = k' := (Option.some.inj (hk'.symm.trans hk)).symm
    by_cases ne : moves = []
    · subst ne
      simp only [List.length_nil, Nat.add_zero] at edge hne
      rcases edge with rfl | ⟨l, hl, rfl⟩ | ⟨l, q, l', hj, -, -, -⟩
      · -- no code: the target row's instance, at the same op
        cases empty with
        | true => exact same (hkt.trans hk.symm) (rk rfl)
        | false =>
          rcases hne rfl with h | h | ⟨l, q, l', hj, -, -, -⟩
          · exact absurd rfl h
          · exact absurd rfl h
          · exact boundaryOp_at hj (by simp) (.inr (.inl (by simp [PlainOp])))
      · -- fall-through labels: the target row's instance, past consecutive labels
        have lt : k < ops.length := (List.getElem?_eq_some_iff.mp hl).1
        have hstep : k + 1 ≤ skipLabels ops k := by
          rw [skipLabels, dif_pos lt, if_pos (by
            have hk := (List.getElem?_eq_some_iff.mp hl).2
            simp [isLabelOp, hk])]
          exact le_skipLabels ops (k + 1)
        have hnn : nextNonLabel ops k = nextNonLabel ops (skipLabels ops k) := by
          have : ∀ j, nextNonLabel ops j = nextNonLabel ops (skipLabels ops j) := by
            intro j
            induction j using skipLabels.induct ops with
            | case1 j hj hlab ih =>
              cases hop : ops[j] with
              | Label lbl =>
                have hlj : ops[j]? = some (.Label lbl) := by rw [List.getElem?_eq_getElem hj, hop]
                rw [skipLabels, dif_pos hj, if_pos hlab, ← nextNonLabel_label hlj]
                exact ih
              | _ => simp [isLabelOp, hop] at hlab
            | case2 j hj hlab => rw [skipLabels, dif_pos hj, if_neg hlab]
            | case3 j hj => rw [skipLabels, dif_neg hj]
          exact this k
        rw [hnn]
        exact ihn (ops.length - skipLabels ops k) (by omega) _ _ (Nat.le_refl _) hkt
      · exact boundaryOp_at hj (by simp) (.inr (.inl (by simp [PlainOp])))
    · exact boundaryOp_moves laid movesOk (fun h => absurd h ne)
  · -- `return`
    obtain ⟨ops', k', moves, l, kRet, hops', hk', laid, movesOk, -, -, exit, hret⟩ := rok.ops
    obtain rfl := funcs hops'
    obtain rfl : k = k' := (Option.some.inj (hk'.symm.trans hk)).symm
    obtain ⟨op, hop', P⟩ := exit_op exit hret (.inr (.inr rfl))
    exact boundaryOp_moves laid movesOk (fun ne => ⟨op, by subst ne; simpa using hop', P⟩)
  · -- `raise`
    obtain ⟨ops', k', pre, -, -, -, -, -, sym, -, -, hops', hk', laid, movesOk, hcall, -⟩ := rok.ops
    obtain rfl := funcs hops'
    obtain rfl : k = k' := (Option.some.inj (hk'.symm.trans hk)).symm
    refine boundaryOp_moves laid movesOk (fun ne => ⟨.CallRt .Raise sym, ?_, .inl ?_⟩)
    · subst ne; simpa using hcall
    · simp [PlainOp]
  · -- `tail_mfa` / `tail_bif_direct`
    rcases rok with rok | rok
    · obtain ⟨ops', k', moves, thunk, sym, -, -, -, -, -, -, -, -, -, hops', hk', laid, movesOk, hcall, -⟩ :=
        rok.ops
      obtain rfl := funcs hops'
      obtain rfl : k = k' := (Option.some.inj (hk'.symm.trans hk)).symm
      refine boundaryOp_moves laid movesOk (fun ne => ⟨.CallFunc thunk sym, ?_, .inl ?_⟩)
      · subst ne; simpa using hcall
      · simp [PlainOp]
    · obtain ⟨ops', k', moves, thunk, sym, -, -, -, hops', hk', laid, movesOk, hcall, -⟩ := rok.ops
      obtain rfl := funcs hops'
      obtain rfl : k = k' := (Option.some.inj (hk'.symm.trans hk)).symm
      refine boundaryOp_moves laid movesOk (fun ne => ⟨.CallFunc thunk sym, ?_, .inl ?_⟩)
      · subst ne; simpa using hcall
      · simp [PlainOp]
  · -- `tail_direct`
    obtain ⟨ops', k', moves, kTail, f, hops', hk', laid, movesOk, exit, htail, -⟩ := rok.ops
    obtain rfl := funcs hops'
    obtain rfl : k = k' := (Option.some.inj (hk'.symm.trans hk)).symm
    obtain ⟨op, hop', P⟩ := exit_op exit htail (.inl (by simp [PlainOp]))
    exact boundaryOp_moves laid movesOk (fun ne => ⟨op, by subst ne; simpa using hop', P⟩)
  · -- `const_lit`
    obtain ⟨ops', k', moves, d, hops', hk', laid, movesOk, ⟨n, -, hlea⟩, -⟩ := lok.ops
    obtain rfl := funcs hops'
    obtain rfl : k = k' := (Option.some.inj (hk'.symm.trans hk)).symm
    refine boundaryOp_moves laid movesOk (fun ne => ⟨.LeaSym d (.Literal n), ?_, .inl ?_⟩)
    · subst ne; simpa using hlea
    · simp [PlainOp]
  · -- `cons_get`
    obtain ⟨ops', k', moves, d, b, off, hops', hk', laid, movesOk, hload, -⟩ := cok.ops
    obtain rfl := funcs hops'
    obtain rfl : k = k' := (Option.some.inj (hk'.symm.trans hk)).symm
    refine boundaryOp_moves laid movesOk (fun ne => ⟨.Load d b off, ?_, .inl ?_⟩)
    · subst ne; simpa using hload
    · simp [PlainOp]
  · -- `switch`
    obtain ⟨ops', k', pre, key, hops', hk', laid, preOk, -, -, nonempty, chain⟩ := swok.ops
    obtain rfl := funcs hops'
    obtain rfl : k = k' := (Option.some.inj (hk'.symm.trans hk)).symm
    obtain ⟨a, imm, hcmp⟩ := chain.first nonempty
    refine boundaryOp_moves laid preOk (fun ne => ⟨.CmpRI a imm, ?_, .inl ?_⟩)
    · subst ne; simpa using hcmp
    · simp [PlainOp]

end BeamcProofs.Sim.F0

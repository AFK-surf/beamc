/-
# Every boundary of the F0 hop keeps the heap-limit word at its next write (`hopR_storeKept`)

`MachEv.Guard`'s `StoreKept` (lead ruling 12-12 07:43, L1, and (α)) looks past `Label`s to the
first op that is not one (`nextNonLabel`): the first hop's block is `Label* op`. A flight whose
last step is a `Label` completes at a boundary whose next op is that boundary's; this file gives
`StoreKept` of every boundary (`HopR`) from `MachRel` and the rows (`F0RowsT`), with no further
premise.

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

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {s : MachEv.State W}

/-- A covered move is not a `Label`. -/
theorem moveOk_not_label {g : Nat} {op : mach.MachOp} (ok : MoveOk arch abi prog g op) :
    ∀ l, op ≠ .Label l := by
  intro l heq; subst heq; exact ok

/-- A covered move is not a `DivRem`. -/
theorem moveOk_not_divRem {g : Nat} {op : mach.MachOp} (ok : MoveOk arch abi prog g op) :
    ∀ rem, op ≠ .DivRem rem := by
  intro rem heq; subst heq; exact ok

/-- **A run of covered moves starts at a write that keeps the heap-limit word.** -/
theorem writeKept_moves {lim : Nat} (archOk : ArchOk arch) (abiOk : AbiOk abi)
    (hv : HeapViewWriteOutside) (env : MoveEnv arch abi prog s lim) {ops moves : List mach.MachOp}
    {k : Nat} (laid : ∀ i (h : i < moves.length), ops[k + i]? = some moves[i])
    (movesOk : ∀ op ∈ moves, MoveOk arch abi prog s.func op) (ne : moves ≠ []) :
    nextNonLabel ops k = k ∧ WriteKeptAt abi s ops k := by
  obtain ⟨m0, rest, rfl⟩ : ∃ m0 rest, moves = m0 :: rest := by
    cases moves with
    | nil => exact absurd rfl ne
    | cons m0 rest => exact ⟨m0, rest, rfl⟩
  have h0 : ops[k]? = some m0 := by
    have h := laid 0 (by simp)
    rw [Nat.add_zero] at h
    exact h
  have ok0 : MoveOk arch abi prog s.func m0 := movesOk m0 (List.mem_cons_self ..)
  refine ⟨nextNonLabel_of_not_label h0 (moveOk_not_label ok0), ?_, fun rem hst => ?_⟩
  · intro r b off hst
    rw [h0] at hst; cases hst
    obtain ⟨-, -, -, -, untouched, -⟩ := moveEff_spec archOk abiOk hv env ok0
    exact untouched _ (untouched_ctx abiOk env (f := .heapLimit) (fun _ h => by cases h))
  · rw [h0] at hst; cases hst
    exact (moveOk_not_divRem ok0 rem rfl).elim

/-- An op that is neither a `Label` nor writes memory: its `nextNonLabel` is itself, kept. -/
theorem writeKept_op {ops : List mach.MachOp} {k : Nat} {op : mach.MachOp}
    (h : ops[k]? = some op) (nl : ∀ l, op ≠ .Label l) (ns : ∀ r b off, op ≠ .Store r b off)
    (nd : ∀ rem, op ≠ .DivRem rem) : WriteKeptAt abi s ops (nextNonLabel ops k) := by
  rw [nextNonLabel_of_not_label h nl]
  exact writeKeptAt_of_op h ns nd

/-- The moves of a row, then an op that is neither a `Label` nor writes memory. -/
theorem writeKept_movesThen {lim : Nat} (archOk : ArchOk arch) (abiOk : AbiOk abi)
    (hv : HeapViewWriteOutside) (env : MoveEnv arch abi prog s lim) {ops moves : List mach.MachOp}
    {k : Nat} (laid : ∀ i (h : i < moves.length), ops[k + i]? = some moves[i])
    (movesOk : ∀ op ∈ moves, MoveOk arch abi prog s.func op) {op : mach.MachOp}
    (hop : moves = [] → ops[k]? = some op) (nl : ∀ l, op ≠ .Label l)
    (ns : ∀ r b off, op ≠ .Store r b off) (nd : ∀ rem, op ≠ .DivRem rem) :
    WriteKeptAt abi s ops (nextNonLabel ops k) := by
  by_cases ne : moves = []
  · exact writeKept_op (hop ne) nl ns nd
  · obtain ⟨hk, kept⟩ := writeKept_moves archOk abiOk hv env laid movesOk ne
    rw [hk]; exact kept

/-- The op after the exit of a frame (`ExitOps`): `FrameExit`, or the given op when the frame is
empty. -/
theorem writeKept_exit {ops : List mach.MachOp} {g k kRet : Nat} {op : mach.MachOp}
    (exit : ExitOps prog g ops k kRet) (hret : ops[kRet]? = some op) (nl : ∀ l, op ≠ .Label l)
    (ns : ∀ r b off, op ≠ .Store r b off) (nd : ∀ rem, op ≠ .DivRem rem) :
    ∃ op', ops[k]? = some op' ∧ (∀ l, op' ≠ .Label l) ∧ (∀ r b off, op' ≠ .Store r b off) ∧
      (∀ rem, op' ≠ .DivRem rem) := by
  rcases exit with ⟨-, rfl⟩ | ⟨-, fr, -, hfe, -⟩
  · exact ⟨op, hret, nl, ns, nd⟩
  · exact ⟨_, hfe, by simp, by simp, by simp⟩

/-- **Every boundary of the hop keeps the heap-limit word at its next write.** -/
theorem hopR_storeKept {tails : Prop} {cert : Cert} {p : ssa.SsaProgram} {code : FullSsa.Program}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {bootSp : BitVec 64} {runtime : Runtime W}
    (ok : HopOkT tails W arch abi prog cert p code thunkOf unpack exportOf)
    {t : FullMachine.State W} (hr : HopR arch abi prog cert bootSp runtime code s t) :
    StoreKept abi prog s := by
  obtain ⟨rel, -, -⟩ := hr
  obtain ⟨fc, hfc, -, hop, -⟩ := rel.here
  have env := machRel_moveEnv rel
  obtain ⟨rank, rows⟩ := ok.rows s.func fc hfc
  intro ops hops
  have funcs : ∀ {ops' : List mach.MachOp}, prog.funcs[s.func]? = some ops' → ops = ops' :=
    fun h => by rw [hops] at h; cases h; rfl
  suffices key : ∀ n pc k, ops.length - k ≤ n → fc.opAt pc = some k →
      WriteKeptAt abi s ops (nextNonLabel ops k) from key _ _ _ (Nat.le_refl _) hop
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro pc
  refine (measure rank).wf.induction pc (C := fun pc => ∀ k, ops.length - k ≤ n →
    fc.opAt pc = some k → WriteKeptAt abi s ops (nextNonLabel ops k)) ?_
  intro pc ihr k hn hk
  have same : ∀ {pc'}, fc.opAt pc' = fc.opAt pc → rank pc' < rank pc →
      WriteKeptAt abi s ops (nextNonLabel ops k) := fun h lt => ihr _ lt k hn (h.trans hk)
  rcases rows pc k hk with
    (⟨n', iat, sok, rk⟩ |
    ⟨d, ins, sigs, kind, typed, iat, sok, rk⟩ |
    ⟨cost, ops', moves, k', iat, rok, coldOk, rk⟩ |
    ⟨target, args, b, empty, tat, hb, jok, nodup, typedEdge, rk⟩ |
    ⟨vs, v, tat, hv, rok⟩ |
    ⟨tag, reason, cls0, tat, hc0, rok⟩ |
    ⟨m, f, args, tat, rok, f0, builtin⟩) |
    ⟨htails, callee, id, args, fc', hfc', tat, hl, boxed, rok⟩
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
      · obtain ⟨hk', kept⟩ :=
          writeKept_moves ok.archOk ok.abiOk ok.hv env rok.laid rok.movesOk ne
        rw [hk']; exact kept
    · refine writeKept_movesThen (op := .AluRI .Sub reds imm) ok.archOk ok.abiOk ok.hv env rok.laid
        rok.movesOk (fun ne => ?_) ?_ ?_ ?_
      · subst ne; simpa using halu
      all_goals simp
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
          · exact writeKept_op hj (by simp) (by simp) (by simp)
      · -- a fall-through label: the target row's instance, one op further
        have lt : k < ops.length := (List.getElem?_eq_some_iff.mp hl).1
        rw [← nextNonLabel_label hl]
        exact ihn (ops.length - (k + 1)) (by omega) _ _ (Nat.le_refl _) hkt
      · exact writeKept_op hj (by simp) (by simp) (by simp)
    · obtain ⟨hk'', kept⟩ := writeKept_moves ok.archOk ok.abiOk ok.hv env laid movesOk ne
      rw [hk'']; exact kept
  · -- `return`
    obtain ⟨ops', k', moves, l, kRet, hops', hk', laid, movesOk, -, -, exit, hret⟩ := rok.ops
    obtain rfl := funcs hops'
    obtain rfl : k = k' := (Option.some.inj (hk'.symm.trans hk)).symm
    obtain ⟨op, hop', nl, ns, nd⟩ := writeKept_exit exit hret (by simp) (by simp) (by simp)
    exact writeKept_movesThen ok.archOk ok.abiOk ok.hv env laid movesOk (fun ne => by subst ne; simpa using hop') nl ns nd
  · -- `raise`
    obtain ⟨ops', k', pre, -, -, -, -, -, sym, -, -, hops', hk', laid, movesOk, hcall, -⟩ := rok.ops
    obtain rfl := funcs hops'
    obtain rfl : k = k' := (Option.some.inj (hk'.symm.trans hk)).symm
    refine writeKept_movesThen (op := .CallRt .Raise sym) ok.archOk ok.abiOk ok.hv env laid movesOk
      (fun ne => ?_) ?_ ?_ ?_
    · subst ne; simpa using hcall
    all_goals simp
  · -- `tail_mfa`
    obtain ⟨ops', k', moves, thunk, sym, -, -, -, -, -, -, -, -, -, hops', hk', laid, movesOk, hcall, -⟩ :=
      rok.ops
    obtain rfl := funcs hops'
    obtain rfl : k = k' := (Option.some.inj (hk'.symm.trans hk)).symm
    refine writeKept_movesThen (op := .CallFunc thunk sym) ok.archOk ok.abiOk ok.hv env laid movesOk
      (fun ne => ?_) ?_ ?_ ?_
    · subst ne; simpa using hcall
    all_goals simp
  · -- `tail_direct`
    obtain ⟨ops', k', moves, kTail, f, hops', hk', laid, movesOk, exit, htail, -⟩ := rok.ops
    obtain rfl := funcs hops'
    obtain rfl : k = k' := (Option.some.inj (hk'.symm.trans hk)).symm
    obtain ⟨op, hop', nl, ns, nd⟩ := writeKept_exit exit htail (by simp) (by simp) (by simp)
    exact writeKept_movesThen ok.archOk ok.abiOk ok.hv env laid movesOk (fun ne => by subst ne; simpa using hop') nl ns nd

end BeamcProofs.Sim.F0

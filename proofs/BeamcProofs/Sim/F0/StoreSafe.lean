/-
# STORE-SAFE: every boundary keeps the heap-limit word at its next write and the boot return
address at its next top-level return, for any program whose rows are certified (LV, 12-12)

`hopR_kept` (`StoreKeptRows`) for the F0 hop, with its row premise weakened to what the strict
linear checker gives (`SafeRows`): every certified boundary is an F0 row (`RowCert`) or the local
part of a direct tail call (`TailDirectRowOk`), and with the boundary given by `MachRel` alone.

The store sites: every `Store` the rows lay down is a covered move (`MoveOk`, `AddrOk`): a slot of
the frame below its save area, or an x-register field of `ctx` (`XOff`, never the heap-limit
word). No row template stores through the heap register. A covered store keeps every word apart
from the frame's slot area and the x registers (`moveEff_spec`), the heap-limit word among them
(`untouched_ctx`); a `Ret` at a boundary of the entry activation is that of a frameless function,
whose return address is the boot one (`machRel_raOf_frameless`).
-/
import BeamcProofs.Sim.F0.StoreKeptRows
import BeamcProofs.Sim.F0.CertCheck

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open MachEv MachRel

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {s : MachEv.State W}

/-- **The rows STORE-SAFE needs**: every certified boundary of every function is an F0 row or the
local part of a direct tail call (what `CertCheck.checkFunc_sound_local` gives per function). -/
def SafeRows (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat)) (code : FullSsa.Program) (cert : Cert) : Prop :=
  ∀ g fc, cert.funcs g = some fc → ∃ rank : Nat → Nat, ∀ pc k, fc.opAt pc = some k →
    RowCert arch abi prog tbl unpack code g fc rank pc ∨
      ∃ (callee : Nat) (fc' : FuncCert) (id : ssa.FuncId) (args : alloc.vec.Vec ssa.ValId),
        fc.TermAt pc (.TailCallDirect id args) ∧ TailDirectRowOk arch abi prog tbl g fc pc callee fc' args.val

/-- The F0 hop's rows are safe rows. -/
theorem F0RowsT.safe {tails : Prop} {tbl : AbiTable W} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {p : ssa.SsaProgram} {code : FullSsa.Program} {cert : Cert}
    (rows : F0RowsT tails arch abi prog tbl unpack p code cert) :
    SafeRows arch abi prog tbl unpack code cert := by
  intro g fc hfc
  obtain ⟨rank, h⟩ := rows g fc hfc
  refine ⟨rank, fun pc k hk => ?_⟩
  rcases h pc k hk with r | ⟨-, callee, id, args, fc', -, tat, -, -, rok⟩
  · exact .inl r
  · exact .inr ⟨callee, fc', id, args, tat, rok⟩

/-- **STORE-SAFE**: a boundary (`MachRel`) of a program with safe rows keeps the heap-limit word at
its next write (`StoreKept`) and has the boot return address at its next top-level return
(`RetKept`). -/
theorem storeSafe {cert : Cert} {code : FullSsa.Program} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {bootSp : BitVec 64} {t : FullMachine.State W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside)
    (rows : SafeRows arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) unpack code cert)
    (rel : MachRel arch abi prog cert bootSp s t) :
    StoreKept abi prog s ∧ RetKept arch prog s := by
  obtain ⟨fc, hfc, -, hop, -⟩ := rel.here
  have env := machRel_moveEnv rel
  obtain ⟨rank, rows⟩ := rows s.func fc hfc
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
              obtain ⟨-, -, -, -, untouched, -⟩ := moveEff_spec archOk abiOk hv env mv
              exact untouched _ (untouched_ctx abiOk env (f := .heapLimit) (fun _ h => by cases h))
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
        · exact machRel_raOf_frameless archOk rel top hf0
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
    ⟨callee, fc', id, args, tat, rok⟩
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
      · -- a fall-through label: the target row's instance, one op further
        have lt : k < ops.length := (List.getElem?_eq_some_iff.mp hl).1
        rw [← nextNonLabel_label hl]
        exact ihn (ops.length - (k + 1)) (by omega) _ _ (Nat.le_refl _) hkt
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
  · -- `tail_mfa`
    obtain ⟨ops', k', moves, thunk, sym, -, -, -, -, -, -, -, -, -, hops', hk', laid, movesOk, hcall, -⟩ :=
      rok.ops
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

/-- `hopR_kept` from STORE-SAFE. -/
theorem hopR_kept' {tails : Prop} {cert : Cert} {p : ssa.SsaProgram} {code : FullSsa.Program}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {bootSp : BitVec 64} {runtime : Runtime W}
    (ok : HopOkT tails W arch abi prog cert p code thunkOf unpack exportOf)
    {t : FullMachine.State W} (hr : HopR arch abi prog cert bootSp runtime code s t) :
    StoreKept abi prog s ∧ RetKept arch prog s :=
  storeSafe ok.archOk ok.abiOk ok.hv ok.rows.safe hr.1

/-! ## Safe rows from the strict linear checker -/

open BeamcProofs.Sim.F0.CertCheck in
/-- **The checker's rows are safe**: when every certified function is one `check_func_cert`
accepts (`CertCheck.checkFunc`, mirror layer) and every direct tail call names a function with an
entry block, the rows are safe (`CertCheck.checkFunc_sound_local`). -/
theorem safeRows_of_check {cert : Cert} {code : FullSsa.Program} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {atoms : List String} {fns : List ssa.SsaFunction}
    (pf : ProgFits atoms prog thunkOf unpack) (ff : FuncsFit fns thunkOf)
    (hexp : ∀ m f n, F0Builtin (prog.atomName m) (prog.atomName f) n → code.exports m f n = .builtin)
    (checked : ∀ g fc, cert.funcs g = some fc → ∃ (fx : Fx) (modAtom base : Nat) (entry : List ssa.ValId),
      fx.arch = arch ∧ fns[g]? = some fx.f ∧ Fits fx prog g ∧ (fx.f.blocks.val[0]?).map (fun b => b.params.val) = some entry ∧
        checkFunc fx atoms fns = true ∧ fc = toFuncCert fx.f modAtom base entry fx.rows)
    (tails : ∀ (g : Nat) (f : ssa.SsaFunction), fns[g]? = some f → ∀ (row : Nat) (blk : ssa.SsaBlock)
      (id : ssa.FuncId) (args : alloc.vec.Vec ssa.ValId),
      f.blocks.val[row]? = some blk → blk.term = .TailCallDirect id args →
        ∃ h, fns[id.val]? = some h ∧ h.blocks.val ≠ []) :
    SafeRows arch AbiWitness.abiReal prog (abiTable (W := W) arch thunkOf unpack exportOf) unpack code cert := by
  intro g fc hfc
  obtain ⟨fx, modAtom, base, entry, harch, hfns, fits, hentry, hc, rfl⟩ := checked g fc hfc
  subst harch
  have sound := (checkFunc_sound_local (W := W) (thunkOf := thunkOf) (exportOf := exportOf)
    (modAtom := modAtom) (base := base) (code := code) fits pf ff hexp hentry hc).1
  refine ⟨rankFn fx base, fun pc k hk => ?_⟩
  rcases sound pc k hk with r | ⟨id, args, tat, all⟩
  · exact .inl r
  · obtain ⟨row, blk, hrow, hterm, hpc⟩ := tat
    obtain ⟨f, hf, hne⟩ := tails g fx.f hfns row blk id args hrow hterm
    obtain ⟨b, hb⟩ : ∃ b, f.blocks.val[0]? = some b := by
      cases hbl : f.blocks.val with
      | nil => exact absurd hbl hne
      | cons b _ => exact ⟨b, rfl⟩
    obtain ⟨rok, -⟩ := all (toFuncCert f 0 0 b.params.val []) hf (by simp [toFuncCert, hb])
    exact .inr ⟨id.val, _, id, args, ⟨row, blk, hrow, hterm, hpc⟩, rok⟩

end BeamcProofs.Sim.F0

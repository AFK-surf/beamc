import BeamcProofs.RouteB.Checker.EventTgt
import BeamcProofs.RouteB.Checker.FollowStub
import BeamcProofs.RouteB.Checker.RunInd
import BeamcProofs.RouteB.E2.AdmittedF0
import BeamcProofs.RouteB.E2.ApplyMfaRun
import BeamcProofs.RouteB.E2.CallRun

/-!
# What a packed resolver is called with, and what it gives back (`RunsOwe.xret`, MACRO-FACTS; LV)

The producer accepts a packed resolver only when the last write of argument 1 before it, in the same straight line, is
a constant `k` that decodes to a builtin it admits (`E2.one_op_applyMfaPacked_barrier`, `_tail`). A run from the boot
state comes to the resolver along that line (`E2.lineRun_of_init`), so argument 1 is `k` there (`key_at`): no walk
invariant is asked. The resolver then runs that builtin, and hands back `beamc_xret` unless it raised
(`E2.applyMfa_builtin_ret`): `xret_at`.

`xret_owed` is `FollowStub.RunsOwe.xret`: of the followed run it reads only where the run is (`RunPos.Pos`), that the
resolver is a call of the producer's table. Premises, of the program: `Keys`.
-/

namespace BeamcProofs.RouteB.Checker.ResolverKey

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (ProducerOf)
open BeamcProofs.RouteB.Checker.RunPos
open BeamcProofs.RouteB.Checker.WalkPos (running_of_step)
open BeamcProofs.RouteB.E2 (MfaDecode)
open BeamcProofs.RouteB.E2.AdmittedF0 (mfaDecode_vals f0Builtin_of_check)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World} {σ0 : State World}

/-- **The producer's check of a resolver's target**: `f0_builtin` at the names of the atoms `m`, `f`. -/
def Admitted (atoms : Slice String) (m f n : U32) : Prop :=
  ∃ sm sf dm df,
    Slice.index_usize atoms (UScalar.cast .Usize m) = ok sm ∧
    Slice.index_usize atoms (UScalar.cast .Usize f) = ok sf ∧
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok dm ∧
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok df ∧
    mach_verify.linear.table.f0_builtin dm df (UScalar.cast .Usize n) = ok true

/-- **The resolver's row and names** (of the program): the row reads the key's three 16-bit fields (`Top`'s
`unpackMfa`), the producer's atoms have the program's names, and the packed thunk's id is the resolver's only; the
resolver of terms (`CallRt ApplyMfa`) reads the same export table, whose addresses are x-entries
(`entries`), or a local fun's code, which the program names a function at (`codes`). -/
structure Keys (P : WProg World) (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : Prop where
  sem : (P.tbl.row (.thunk .applyMfaPacked)).sem = .applyMfa (.packed unpack) exportOf
  unpack : ∀ w, unpack w = some (w.toNat % 65536, w.toNat / 65536 % 65536, w.toNat / 4294967296 % 65536)
  atoms : ∀ g, g < P.nfun → ∀ i s, (P.W g).atoms.val[i]? = some s → P.prog.atomName i = s
  uniq : ∀ f : U32, P.tbl.thunkOf f.val = some .applyMfaPacked → mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f
  terms : (P.tbl.row (.rt .ApplyMfa)).sem = .applyMfa .terms exportOf
  fun_ : (P.tbl.row (.rt .ApplyFun)).sem = .applyFun exportOf
  entries : ∀ m f a w, exportOf m f a = some w → RunFrames.XEntry P.prog w
  codes : ∀ w g, P.prog.funcAt w = some g → RunFrames.XEntry P.prog w

/-- What `RunInd` asks of the resolvers' rows. -/
theorem Keys.rows {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (K : Keys P unpack exportOf) : RunInd.ResolverRows P.prog P.tbl unpack exportOf :=
  ⟨K.sem, K.terms, K.fun_, K.entries, K.codes⟩

/-- **What the producer read at a builtin packed resolver**: argument 1's register, the constant it found there, its
decoding, and that the target is admitted (`hbif` excludes a non-tail `B_CALL_APPLY` export call). -/
theorem read_at {g : Nat} (T : TableOf P g) {ci : Usize} (hs : ci.val < (P.X g).segs.val.length) {j : Nat}
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hC : (P.W g).C ci j = some c) {f x : U32}
    (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f) (hop : c.op = .CallFunc f x)
    (hbif : ∀ op imm args roots ws, c.r = .Ok (.Step (.Barrier op imm args roots) ws) →
      op = mach_verify.segprod.B_CALL_BIF) :
    ∃ (a1 : U8) (k : U64) (m fn n : U32), c.pB.ri.args.val[1]? = some a1 ∧
      mach_verify.segprod.const_before (P.W g).mf c.pos a1 = ok (some k) ∧ MfaDecode k m fn n ∧
      Admitted (P.W g).atoms m fn n := by
  have e := c.eq
  rcases EventTgt.rt_answer hC (T.noErr ci hs) (.inr (.inr ⟨f, x, hop⟩)) with ⟨kind, ws, hr⟩ | ⟨hr, -⟩
  · rw [hr, hop] at e
    obtain ⟨op, imm, args, roots, rfl⟩ := callFunc_bar e kind ws rfl
    obtain ⟨a1, k, m, fn, n, h1, h2, -, h3, -, -, -, -, h4, -⟩ :=
      BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier hf e (hbif op imm args roots ws hr)
    exact ⟨a1, k, m, fn, n, h1, h2, h3, h4⟩
  · rw [hr, hop] at e
    obtain ⟨a1, k, m, fn, n, h1, h2, -, h3, -, h4, -⟩ := BeamcProofs.RouteB.E2.one_op_applyMfaPacked_tail hf e
    exact ⟨a1, k, m, fn, n, h1, h2, h3, h4⟩

/-- **A packed resolver at a builtin target (`AtPacked`) is called on an admitted builtin's key**: at a call of the
producer's table, on every run from the boot state. -/
theorem key_at {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (K : Keys P unpack exportOf) (hP : ProducerOf P) {f0 : Nat} (init : MachEv.Init P.arch mabi P.prog f0 s0)
    {τ : Traj (edgeW P mabi) s0} {i : Nat} (hin : InLen τ.len i) (run : (τ.st i).outcome = .running)
    (T : TableOf P (τ.st i).func)
    (args : ∀ ci n (cl : Call (P.W (τ.st i).func).mf (P.W (τ.st i).func).sigs (P.W (τ.st i).func).atoms),
      (P.W (τ.st i).func).C ci n = some cl → cl.pB.ri.args.val.map (·.val) = P.arch.cArgs)
    (hpk : AtPacked P (τ.st i))
    (pr : Produced P (τ.st i)) :
    ∃ m f n, unpack (P.arch.arg (τ.st i).m 1) = some (m, f, n) ∧
      F0Builtin (P.prog.atomName m) (P.prog.atomName f) n := by
  obtain ⟨hc, a1, k, m, fn, n, pos, hpos, h1, h2, h3, h4⟩ := hpk
  obtain ⟨hg, ci, hs, j, c, hj, hC, hp, -⟩ := pr
  have hop : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some c.op := call_opAt c T.code hp.symm
  have hcal := hc
  unfold MachEv.AbiTable.calleeAt at hcal
  rw [hop] at hcal
  obtain ⟨f, x, hcop, _⟩ : ∃ f x, c.op = .CallFunc f x ∧ P.tbl.thunkOf f.val = some .applyMfaPacked := by
    split at hcal
    · cases hcal
    · cases hcal
    · rename_i f x h
      cases ht : P.tbl.thunkOf f.val with
      | none => rw [ht] at hcal; cases hcal
      | some t =>
        rw [ht] at hcal
        cases hcal
        exact ⟨f, x, Option.some.inj h, ht⟩
    · cases hcal
  have hpos_eq : pos = c.pos := UScalar.eq_of_val_eq (hpos.trans hp.symm)
  subst hpos_eq
  obtain ⟨j0, hj0, st, v⟩ := BeamcProofs.RouteB.E2.const_before_value_straight h2
  obtain ⟨mm, lr, hm, -⟩ := BeamcProofs.RouteB.E2.lineRun_of_init (σ := τ.st) (ev := τ.ev) (K := i)
    (fun q hq => τ.step q (hin.le hq)) (by rw [τ.start]; exact init) run rfl T.code hp.symm hj0.le st
    (fun l h => by
      rw [c.atOp, hcop] at h
      cases h)
    (fun cal h => by
      rw [hp, hc] at h
      cases h
      rw [hP.next _ (.inl rfl)]
      exact fun e => by cases e)
  have hri : c.pB.ri = (P.W (τ.st i).func).p0.ri := (T.inv ci hs).ok j c hC |>.pb.2.ri
  have ha : P.arch.arg (τ.st i).m 1 = k.bv := by
    have e : P.arch.cArgs[1]? = some a1.val := by
      rw [← args ci j c hC, hri, List.getElem?_map, h1]
      rfl
    unfold MachEv.Arch.arg
    rw [e, hm]
    exact v mm lr
  exact ⟨m.val, fn.val, n.val, by rw [ha, K.unpack, mfaDecode_vals h3], f0Builtin_of_check (K.atoms _ hg) h4⟩

/-- **A packed resolver that returned gave back `beamc_xret`.** -/
theorem xret_at {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (K : Keys P unpack exportOf) {τ : Traj (edgeW P mabi) s0} {i : Nat} (hin : InLen τ.len (i + 1))
    (hr : Resolved P τ.st i) (hpk : AtPacked P (τ.st i))
    (key : ∃ m f n, unpack (P.arch.arg (τ.st i).m 1) = some (m, f, n) ∧
      F0Builtin (P.prog.atomName m) (P.prog.atomName f) n) :
    (τ.st (i + 1)).m.regs P.arch.retReg = P.prog.xret := by
  obtain ⟨m, f, n, hu, hb⟩ := key
  obtain ⟨-, sat⟩ := BeamcProofs.Sim.F0.step_call' hpk.1 (τ.step i hin)
  rcases BeamcProofs.RouteB.E2.applyMfa_builtin_ret sat K.sem hu hb with ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h hr.2

/-- **A resolver at a position of the run** (`RunPos.Pos`) is called on an admitted builtin's key: the position is in no
cold stub (`SoFar.stub`), so the call is the producer's. -/
theorem key_pos {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (K : Keys P unpack exportOf) (hP : ProducerOf P) {f0 : Nat}
    (init : MachEv.Init P.arch mabi P.prog f0 s0) (T : ∀ g, g < P.nfun → TableOf P g)
    (args : ∀ g, g < P.nfun → ∀ ci n (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci n = some cl →
      cl.pB.ri.args.val.map (·.val) = P.arch.cArgs)
    {τ : Traj (edgeW P mabi) s0} {n : Nat} (hin : InLen τ.len n) (run : (τ.st n).outcome = .running) (H : SoFar σ0 τ)
    (pos : Pos P τ.st n)
    (hpk : AtPacked P (τ.st n)) :
    ∃ m f a, unpack (P.arch.arg (τ.st n).m 1) = some (m, f, a) ∧
      F0Builtin (P.prog.atomName m) (P.prog.atomName f) a := by
  have out : ¬ InStub P τ.st n := fun h => by
    obtain ⟨op, ho, hs⟩ := H.stub n hin h
    have hc := hpk.1
    unfold MachEv.AbiTable.calleeAt at hc
    have ho' : P.prog.opAt (τ.st n).func (τ.st n).m.pc = some op := ho
    rw [ho'] at hc
    split at hc
    · cases hc
    · cases hc
    · rename_i f x e
      cases e
      exact hs.2.1 f x rfl
    · cases hc
  have pr : Produced P (τ.st n) := called_of_pos hP (τ := τ) hin pos out hpk.1
  exact key_at K hP init hin run (T _ pr.1) (args _ pr.1) hpk pr

/-- `key_pos` at the last position of a followed run. -/
theorem key_followed {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (K : Keys P unpack exportOf) (hP : ProducerOf P) {f0 : Nat}
    (init : MachEv.Init P.arch mabi P.prog f0 s0) (T : ∀ g, g < P.nfun → TableOf P g)
    (args : ∀ g, g < P.nfun → ∀ ci n (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci n = some cl →
      cl.pB.ri.args.val.map (·.val) = P.arch.cArgs)
    {τ : Traj (edgeW P mabi) s0} {n : Nat} (hin : InLen τ.len n) (run : (τ.st n).outcome = .running) (H : SoFar σ0 τ)
    (F : FollowedTo σ0 τ n)
    (hpk : AtPacked P (τ.st n)) :
    ∃ m f a, unpack (P.arch.arg (τ.st n).m 1) = some (m, f, a) ∧
      F0Builtin (P.prog.atomName m) (P.prog.atomName f) a := by
  obtain ⟨-, -, -, pos⟩ := F
  exact key_pos K hP init T args hin run H (pos n (Nat.le_refl n)) hpk

/-- **`RunsOwe.xret`**: at the next step of a run followed up to it. -/
theorem xret_owed {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (K : Keys P unpack exportOf) (hP : ProducerOf P) {f0 : Nat} (init : MachEv.Init P.arch mabi P.prog f0 s0)
    (T : ∀ g, g < P.nfun → TableOf P g)
    (args : ∀ g, g < P.nfun → ∀ ci n (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms), (P.W g).C ci n = some cl →
      cl.pB.ri.args.val.map (·.val) = P.arch.cArgs)
    (τ : Traj (edgeW P mabi) s0) (n : Nat) (hn : InLen τ.len (n + 1))
    (H : SoFar σ0 (upto τ n (hn.le (Nat.le_succ n)))) (F : FollowedTo σ0 (upto τ n (hn.le (Nat.le_succ n))) n)
    (hr : Resolved P τ.st n) (hpk : AtPacked P (τ.st n)) : (τ.st (n + 1)).m.regs P.arch.retReg = P.prog.xret :=
  xret_at K hn hr hpk (key_followed (τ := upto τ n (hn.le (Nat.le_succ n))) K hP init T args (inLen_upto n)
    (running_of_step (τ := τ) hn) H F hpk)

end BeamcProofs.RouteB.Checker.ResolverKey

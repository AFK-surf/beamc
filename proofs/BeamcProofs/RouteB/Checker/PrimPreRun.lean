import BeamcProofs.RouteB.Checker.CmpOperandsRun
import BeamcProofs.RouteB.Checker.RtOutPrim

/-!
# A primitive's call has its row's domain (GUARD-PRE's `prim`; EXC-RAW)

`GuardPreRun.RtPre` at `CallRt Prim` (`rtPre_prim`): where a followed run calls it, `RowSem.pre .prim` holds.

* **the pair** (`prim_here`): the machine is at the walk's current call (`CmpOperandsRun.current_rt`), whose barrier the
  target walk takes (`GuardPreRun.barrier_next`), and the source runs silently to the same primitive's row
  (`RtOutPrim.prim_core`);
* **`GetException`**: the source is not stuck there, so its frame holds an exception; the silent run gained none, and
  what the frame holds is what the machine has pending (`CaughtPos.Held`, `HeapMovesRun.here_held`);
* **`ReRaise`**: the first two x registers hold the raw stack trace and the reason the source reads
  (`RtOutPrim.reRaise_args`);
* **the registers and the image**: `RtOutPrim.PrimOk`, a named premise of the program.

The consumer is `StepsOwed`'s `RtOps.rtPre_of`, at a `Prim` call.
-/

namespace BeamcProofs.RouteB.Checker.PrimPreRun

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CaughtPos (Held)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.CmpOperandsRun (current_rt)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.GuardPreRun (barrier_next)
open BeamcProofs.RouteB.Checker.HeapMovesRun (AtBodyAt here_held)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (window_state)
open BeamcProofs.RouteB.Checker.PrimStep
open BeamcProofs.RouteB.Checker.RtOutPrim
open BeamcProofs.RouteB.Checker.RunPos (noCall_of_prop)
open BeamcProofs.RouteB.Checker.WalkPos (running_of_step)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.E2 (LineRun Straight)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.MachEv (heapView)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.Ext (ProcKeep)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-- **At a primitive's call of a followed run**: the walk's current call `cl`, the producer's step, and the source, some
silent rows on, at its row of the same primitive. -/
theorem prim_here {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {g : Nat}
    {s : MachEv.State World} {σs : State World} (S : ProgStat P mabi row sigs) (h : AtBodyAt P g s σs)
    (al8 : (s.m.regs P.arch.heapReg).toNat % 8 = 0) {k0 : U32}
    (hop : P.prog.opAt s.func s.m.pc = some (.CallRt .Prim k0)) :
    ∃ (ci : Usize) (m : Nat) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (a : SymStep) (code nr n : U32)
      (key : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc) (σ1 : State World)
      (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
      (pop : BeamcCore.Opt.ssa.PrimOp) (us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
      s.func = g ∧ (P.W g).C ci m = some cl ∧ cl.op = .CallRt .Prim k0 ∧ s.m.pc = cl.pos.val ∧
      PrimStep (P.W g) cl a code nr n key xs ro ∧ ProcKeep σs σ1 ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step (P.X g).runtime (P.X g).code) σ1 ∧
      SrcPrim P mabi g σ1 s b k sb ds pop us ∧ us.val.length = n.val ∧
      ((code = 18#u32 ∧ pop = .GetException ∧ ds.val.length = 3) ∨
        (code = 22#u32 ∧ pop = .ReRaise ∧ ds.val.length = 0)) := by
  obtain ⟨hg, eC, pin, c0, cm, ma, pw, pi, ci, ar0, w0, y, psT, lits, tr, i, hb, hA, ct, -, ht, hr, -⟩ := h
  have F := S.facts g hg
  have SF := S.fn g hg
  obtain ⟨_, _, _, -, -, -, -, -, -, tp⟩ := id hb
  obtain ⟨hs, c, I, hc, hcop, hp, -, hseen, -, -⟩ :=
    current_rt (sym := .Prim) (k := k0) tp (by rw [F.prog]; exact hop)
  have hlt := I.lt hc
  have cap := I.cap
  have ha := List.getElem?_eq_getElem hlt
  have B0kind : ∃ op imm xs ro, a.kind = .Barrier op imm xs ro ∧ op ≠ mach_verify.segprod.B_BIFCMP := by
    rcases prim_step I (SF.table.noErr ci hs) hc hcop ha with ⟨_, _, _, _, _, _, B0⟩ | ⟨_, _, _, _, _, B0⟩
    · exact ⟨7#u32, _, _, _, B0.kind, by unfold mach_verify.segprod.B_BIFCMP; decide⟩
    · exact ⟨7#u32, _, _, _, B0.kind, by unfold mach_verify.segprod.B_BIFCMP; decide⟩
  obtain ⟨_, _, _, _, hB0kind, hB0ne⟩ := B0kind
  obtain ⟨hpc, ar, ar2, st, st2, cur, cur2, step, op, imm, args, ps', hi, hte, fa, nnv, -⟩ :=
    barrier_next (Reads.ofState s.m) hA ct ht hr hs (by omega) ha hB0kind hB0ne
  obtain ⟨a, code, nr, n, key, xs, ro, σ1, tr1, b, k, sb, ds, pop, us, -, B, -, pk, -, safe, Q, len, hcase,
    -⟩ := prim_core (Reads.ofState s.m) S hg hA ht hpc hs hi hte hb hseen fa nnv hc hcop al8
  exact ⟨ci, _, c, a, code, nr, n, key, xs, ro, σ1, b, k, sb, ds, pop, us, tp.1.trans F.func, hc, hcop, hp, B, pk, safe,
    Q, len, hcase⟩

/-- **GUARD-PRE at `CallRt Prim`** (`GuardPreRun.RtPre` for that symbol): at every primitive call of a followed run the
row's domain holds: a pending exception at `GetException`, a raw stack trace and a reason at `ReRaise`. Used by
`RtOps.rtPre_of`. -/
theorem rtPre_prim {P : WProg World} {s0 : MachEv.State World} {σ0 : State World} {row : MachEv.AbiRow} {sigs : Sigs}
    {cert : MachRel.Cert} (b : Boot P abiReal cert s0 σ0) (S : ProgStat P abiReal row sigs)
    (x86 : P.arch = MachEv.Arch.x86) (PO : PrimOk P)
    {τ : Traj (edgeW P abiReal) s0} {n : Nat} (hin : InLen τ.len n)
    (run : (τ.st n).outcome = .running) (so : SoFar σ0 τ) (H : FollowedTo σ0 τ n)
    (hc : P.tbl.calleeAt P.prog (τ.st n).func (τ.st n).m.pc = some (.rt .Prim)) :
    (P.tbl.row (.rt .Prim)).sem.pre MachEv.Arch.x86 abiReal P.prog (τ.st n) := by
  obtain ⟨k, hop⟩ : ∃ k, P.prog.opAt (τ.st n).func (τ.st n).m.pc = some (.CallRt .Prim k) := by
    have h := hc
    unfold MachEv.AbiTable.calleeAt at h
    split at h
    · rename_i sym k e
      cases h
      exact ⟨k, e⟩
    · cases h
    · rename_i f x e
      cases ht : P.tbl.thunkOf f.val with
      | none => rw [ht] at h; cases h
      | some t => rw [ht] at h; cases h
    · cases h
  have runs : ∀ j, j ≤ n → (τ.st j).outcome = .running := by
    intro j hj
    rcases Nat.lt_or_ge j n with h | h
    · exact running_of_step (τ := τ) (hin.le h)
    · obtain rfl : j = n := by omega
      exact run
  have nS : ¬ InStub P τ.st n := fun h => by
    obtain ⟨op, ho, hs⟩ := so.stub n hin h
    have ho' : P.prog.opAt (τ.st n).func (τ.st n).m.pc = some op := ho
    rw [hop] at ho'
    cases ho'
    rcases hs.2.2.2.2.2 _ _ rfl with h | h <;> cases h
  have nW : ¬ InWindow P τ.st n := fun h => by
    rw [(window_state S.prod hin h).2] at hc
    cases hc
  rcases here_held b S hin (Nat.le_refl n) runs H nS nW with ⟨g, σs, body, held⟩ | hp
  swap
  · rw [noCall_of_prop hp] at hc
    cases hc
  obtain ⟨sem, next⟩ : (P.tbl.row (.rt .Prim)).sem = .prim ∧ (P.tbl.row (.rt .Prim)).resumes = .next := by
    obtain ⟨_, _, _, tbl⟩ := S.tbl
    rw [tbl]
    exact ⟨rfl, rfl⟩
  have hg := body.1
  have F := S.facts g hg
  obtain ⟨ci, m, cl, a, code, nr, n1, key, xs, ro, σ1, bb, kb, sb, ds, pop, us, hf, hC, hcop, hp, B, pk, safe, Q, len,
    hcase⟩ := prim_here S body (memHere_run b n hin (so.mem n hin)).al8 hop
  -- the registers
  obtain ⟨r1, hr1, hdesc⟩ := B.desc
  obtain ⟨r2, cnt, hr2, hcnt, small, en⟩ := B.count
  obtain ⟨l, imm, K, o1, i1, e1, e2⟩ := B.check
  have C := PO g hg ci m cl hC k hcop code key r1 hr1 hdesc
    ⟨l, imm, K, o1, (BeamcProofs.CertCheck.SegprodSound.imm_cast_bv e1 e2).symm.trans rfl⟩
  obtain ⟨f0, _, _, _, init, -⟩ := b.boot
  have line : ∀ j, j < cl.pos.val → Straight (P.W g).mf.ops.val j cl.pos.val →
      ∃ ms : Nat → MState, LineRun (P.W g).mf.ops.val ms j cl.pos.val ∧ (τ.st n).m = ms cl.pos.val ∧
        (τ.st n).m.env = P.prog.consts g := fun j hj str =>
    BeamcProofs.RouteB.E2.lineRun_of_init (σ := τ.st) (ev := τ.ev) (K := n)
      (fun q hq => τ.step q (hin.le hq)) (by rw [τ.start]; exact init) run hf F.code hp hj.le str
      (fun l h => by
        rw [cl.atOp, hcop] at h
        cases h)
      (fun cal h => by
        rw [hf, hp] at hc
        obtain rfl := Option.some.inj (hc.symm.trans h)
        rw [next]
        exact fun e => by cases e)
  have named : P.prog.primOf (P.arch.arg (τ.st n).m 1).toNat = some code.val := by
    obtain ⟨j, hj, str, main⟩ := C.desc
    obtain ⟨ms, lr, hm, henv⟩ := line j hj str
    rw [hm] at henv ⊢
    exact main ms lr henv
  have count : P.arch.arg (τ.st n).m 2 = cnt.bv := by
    obtain ⟨j, hj, str, main⟩ := C.count r2 cnt hr2 hcnt
    obtain ⟨ms, lr, hm, -⟩ := line j hj str
    rw [hm]
    exact main ms lr
  have hn1 : n1.val = cnt.val := by
    rw [en]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have counted : ∀ j : Nat, us.val.length = j → j < 2 ^ 64 → P.arch.arg (τ.st n).m 2 = BitVec.ofNat 64 j := by
    intro j hj _
    rw [count]
    apply BitVec.eq_of_toNat_eq
    have h : cnt.bv.toNat = cnt.val := rfl
    rw [h, BitVec.toNat_ofNat]
    omega
  rw [← x86, sem]
  rcases hcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · obtain ⟨empty, hd, e, he⟩ := getException_held Q safe
    refine Or.inl ⟨named, counted 0 (by rw [empty]; rfl) (by omega), e, ?_⟩
    exact held.link.1 hd e (pk.caught _ he)
  · obtain ⟨cls, reason, two, -, raw, val⟩ := reRaise_args S hg Q safe
    exact Or.inr ⟨named, counted 2 two (by omega), cls, reason, raw, val⟩

end BeamcProofs.RouteB.Checker.PrimPreRun

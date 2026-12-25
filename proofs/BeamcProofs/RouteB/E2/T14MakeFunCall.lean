import BeamcProofs.RouteB.E2.T14MakeFun
import BeamcProofs.RouteB.E2.LookBack
import BeamcProofs.CertCheck.CutArgLoc
import BeamcProofs.CertCheck.SegprodGcSite
import BeamcProofs.Sim.MachEv

/-!
# T14-MAKEFUN, the machine half: the call's registers and its result

`t14_makeFun` (the producer half) reads the callee `f`, the user arity `k` and the capture count `n`
off the ops before the call. Here they are the values the argument registers hold at the call:

* `LineRun`: a straight-line run of local steps, one state per op index.
* `lineRun_keeps`: a run over ops that do not `may_write r` leaves `r` (`machStep_keeps`).
* `const_before_value` / `xentry_before_value`: on every straight-line run into `pos` from the op the
  look-back found, the register holds the constant / the x-entry address (`const_before_sound` /
  `xentry_before_sound`). `may_write` is true of a `Label` and of every call, so no jump lands and no
  call returns between that op and `pos`.
* `t14_makeFun_call`: a `CallRt MakeFun` the producer accepted, run by `RowSem.makeFun` from such a
  state, emits nothing, leaves the world, and returns the closure of `f` of user arity `np(f) - n`
  over the first `n` x registers: the barrier `B_MAKE_FUN [f]` on `xreg_words n`.

Premises of `t14_makeFun_call`: `ri` (the producer's registers are `regs_of (reg_info target)`, which
`SegprodDispatch.segSound` gives for every producer state of an accepted `produce`), `args` (the model's
argument registers are the target's: `CutArgLoc.regArgs_x86` / `regArgs_a64`), and `link` (the
x-entry symbol resolves to the callee: `MakeFunLink.xentry`, the existing row `FUNINDEX-OF-IMAGE`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.E2

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv

/-- A straight-line run of local steps over ops `lo .. hi`: `st i` is the state at op `i`. -/
structure LineRun (ops : List beamc_core.mach.MachOp) (st : Nat → MState) (lo hi : Nat) : Prop where
  pc : ∀ i, lo ≤ i → i ≤ hi → (st i).pc = i
  step : ∀ i, lo ≤ i → i < hi → MachStep ops (st i) (st (i + 1))

theorem LineRun.mono {ops : List beamc_core.mach.MachOp} {st : Nat → MState} {lo lo' hi : Nat}
    (run : LineRun ops st lo hi) (h : lo ≤ lo') : LineRun ops st lo' hi :=
  ⟨fun i a b => run.pc i (le_trans h a) b, fun i a b => run.step i (le_trans h a) b⟩

/-- An op a straight-line run goes through: a local op that falls through and that nothing but the op
before it reaches (no label, unconditional jump, call, return, frame op or trap). A `Jcc` counts: the
run is on its untaken side. -/
def StraightOp : beamc_core.mach.MachOp → Prop
  | .Label _ | .Jmp _ | .CallFunc _ _ | .CallRt _ _ | .TailJmpFunc _ | .GrowStack _
  | .FrameEnter _ | .FrameExit _ | .Ret | .Trap | .CallInd _ _ | .TailJmpInd _ => False
  | _ => True

/-- Ops `lo .. hi - 1` are `StraightOp`s. -/
def Straight (ops : List beamc_core.mach.MachOp) (lo hi : Nat) : Prop :=
  ∀ q, lo ≤ q → q < hi → ∃ op, ops[q]? = some op ∧ StraightOp op

theorem Straight.mono {ops : List beamc_core.mach.MachOp} {lo lo' hi : Nat} (s : Straight ops lo hi)
    (h : lo ≤ lo') : Straight ops lo' hi := fun q a b => s q (le_trans h a) b

/-- **The look-backs go over straight-line ops only** (`may_write` is true of every other op). -/
theorem straight_of_noWriter {mf : BeamcCore.Mach.mach.PhysMachFunction} {r : Std.U8} {lo hi : Nat}
    (nw : NoWriter mf r lo hi) : Straight mf.ops.val lo hi := by
  intro q a b
  obtain ⟨op, hop, hw⟩ := nw q a b
  refine ⟨op, hop, ?_⟩
  cases op <;> first
    | trivial
    | (simp [mach_verify.segprod.may_write] at hw)

/-- The op a look-back found, then the ops it went over. -/
theorem straight_cons {mf : BeamcCore.Mach.mach.PhysMachFunction} {r : Std.U8} {j hi : Nat}
    {op : beamc_core.mach.MachOp} (hop : mf.ops.val[j]? = some op) (h : StraightOp op)
    (nw : NoWriter mf r (j + 1) hi) : Straight mf.ops.val j hi := by
  intro q a b
  rcases Nat.eq_or_lt_of_le a with rfl | a
  · exact ⟨op, hop, h⟩
  · exact straight_of_noWriter nw q a b

/-- A straight-line run over ops that do not write `r` leaves `r`. -/
theorem lineRun_keeps {mf : BeamcCore.Mach.mach.PhysMachFunction} {st : Nat → MState} {r : Std.U8}
    {lo : Nat} : ∀ d, LineRun mf.ops.val st lo (lo + d) → NoWriter mf r lo (lo + d) →
      (st (lo + d)).regs r.val = (st lo).regs r.val
  | 0, _, _ => rfl
  | d + 1, run, nw => by
    have ih := lineRun_keeps d ⟨fun i a b => run.pc i a (by omega), fun i a b => run.step i a (by omega)⟩
      (fun q a b => nw q a (by omega))
    obtain ⟨op, hop, hw⟩ := nw (lo + d) (by omega) (by omega)
    have s := run.step (lo + d) (by omega) (by omega)
    have k := machStep_keeps s (by rw [run.pc (lo + d) (by omega) (by omega)]; exact hop) hw
    exact k.trans ih

/-- A straight-line run keeps the function's constants. -/
theorem lineRun_env {ops : List beamc_core.mach.MachOp} {st : Nat → MState} {lo : Nat} :
    ∀ d, LineRun ops st lo (lo + d) → (st (lo + d)).env = (st lo).env
  | 0, _ => rfl
  | d + 1, run => by
    have ih := lineRun_env d ⟨fun i a b => run.pc i a (by omega), fun i a b => run.step i a (by omega)⟩
    exact (run.step (lo + d) (by omega) (by omega)).env_eq.trans ih

theorem machStep_movRI {ops : List beamc_core.mach.MachOp} {m m' : MState} {d : Std.U8} {k : Std.U64}
    (h : MachStep ops m m') (hop : ops[m.pc]? = some (.MovRI d k)) : m'.regs d.val = k.bv := by
  cases h <;> simp_all [MState.set, MState.adv]

theorem machStep_leaSym {ops : List beamc_core.mach.MachOp} {m m' : MState} {d : Std.U8}
    {sym : beamc_core.mach.SymRef} (h : MachStep ops m m')
    (hop : ops[m.pc]? = some (.LeaSym d sym)) : m'.regs d.val = m.env.syms sym := by
  cases h <;> simp_all [MState.set, MState.adv]

/-- **What `const_before` found is the register's value at `pos`**, on every straight-line run into
`pos` from the `MovRI` it found. -/
theorem const_before_value_straight {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize} {r : Std.U8}
    {k : Std.U64} (h : mach_verify.segprod.const_before mf pos r = ok (some k)) :
    ∃ j, j < pos.val ∧ Straight mf.ops.val j pos.val ∧
      ∀ st, LineRun mf.ops.val st j pos.val → (st pos.val).regs r.val = k.bv := by
  obtain ⟨j, hj, hop, nw⟩ := const_before_sound h
  refine ⟨j, hj, straight_cons hop trivial nw, fun st run => ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
  have hd' : pos.val = (j + 1) + d := hd
  have s := machStep_movRI (run.step j le_rfl hj) (by rw [run.pc j le_rfl hj.le]; exact hop)
  rw [hd'] at nw run ⊢
  exact (lineRun_keeps d (run.mono (Nat.le_succ j)) nw).trans s

theorem machStep_movRR {ops : List beamc_core.mach.MachOp} {m m' : MState} {d s : Std.U8}
    (h : MachStep ops m m') (hop : ops[m.pc]? = some (.MovRR d s)) :
    m'.regs d.val = m.regs s.val := by
  cases h <;> simp_all [MState.set, MState.adv]

/-- **What `count_before` found is the register's value at `pos`**, on every straight-line run into
`pos` from the `MovRI` it found: the copy before `pos`, if it read one, moves that value. -/
theorem count_before_value_straight {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize} {r : Std.U8}
    {k : Std.U64} (h : mach_verify.segprod.count_before mf pos r = ok (some k)) :
    ∃ j, j < pos.val ∧ Straight mf.ops.val j pos.val ∧
      ∀ st, LineRun mf.ops.val st j pos.val → (st pos.val).regs r.val = k.bv := by
  rcases count_before_some h with h | ⟨q, s, hq, hop, h⟩
  · exact const_before_value_straight h
  obtain ⟨j, hj, hs, v⟩ := const_before_value_straight h
  refine ⟨j, by omega, fun i a b => ?_, fun st run => ?_⟩
  · rcases Nat.lt_or_ge i q.val with c | c
    · exact hs i a c
    · have e : i = q.val := by omega
      rw [e]
      exact ⟨_, hop, trivial⟩
  · have r1 := v st ⟨fun i a b => run.pc i a (by omega), fun i a b => run.step i a (by omega)⟩
    have s1 := machStep_movRR (run.step q.val hj.le (by omega))
      (by rw [run.pc q.val hj.le (by omega)]; exact hop)
    rw [hq] at s1
    exact s1.trans r1

/-- `const_before_value_straight` without the ops in between. -/
theorem const_before_value {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize} {r : Std.U8}
    {k : Std.U64} (h : mach_verify.segprod.const_before mf pos r = ok (some k)) :
    ∃ j, j < pos.val ∧ ∀ st, LineRun mf.ops.val st j pos.val → (st pos.val).regs r.val = k.bv :=
  let ⟨j, hj, _, v⟩ := const_before_value_straight h
  ⟨j, hj, v⟩

/-- **What `xentry_before` found is the register's value at `pos`**: the address of the x-entry
symbol, on every straight-line run into `pos` from the `LeaSym` it found. -/
theorem xentry_before_value {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize} {r : Std.U8}
    {f : Std.U32} (h : mach_verify.segprod.xentry_before mf pos r = ok (some f)) :
    ∃ j, j < pos.val ∧ Straight mf.ops.val j pos.val ∧ ∀ st, LineRun mf.ops.val st j pos.val →
      (st pos.val).regs r.val = (st pos.val).env.syms (.XEntry f) := by
  obtain ⟨j, hj, hop, nw⟩ := xentry_before_sound h
  refine ⟨j, hj, straight_cons hop trivial nw, fun st run => ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
  have hd' : pos.val = (j + 1) + d := hd
  have s := machStep_leaSym (run.step j le_rfl hj) (by rw [run.pc j le_rfl hj.le]; exact hop)
  have e := (run.step j le_rfl hj).env_eq
  rw [hd'] at nw run ⊢
  rw [lineRun_env d (run.mono (Nat.le_succ j)), e]
  exact (lineRun_keeps d (run.mono (Nat.le_succ j)) nw).trans s

/-- Argument `i` of the model's runtime call is the producer's `ri.args[i]`. -/
theorem arg_of_ri {t : BeamcCore.Opt.Target} {arch : Arch} {rg : mach_verify.segprod.Regs} {i : Nat}
    {r : Std.U8} (m : MState)
    (hri : ∃ ri, BeamcCore.CertCheck.mach.reg_info t = ok ri ∧ mach_verify.segprod.regs_of ri = ok rg)
    (hargs : arch.cArgs = BeamcProofs.CertCheck.CutArgLoc.regArgs t)
    (h : rg.args.val[i]? = some r) : arch.arg m i = m.regs r.val := by
  obtain ⟨ri, hri, hrg⟩ := hri
  rw [(BeamcProofs.CertCheck.SegprodGcSite.regs_of_fields hrg).1] at h
  have e : arch.cArgs[i]? = some r.val := by
    rw [hargs, ← BeamcProofs.CertCheck.CutArgLoc.reg_info_args hri, List.getElem?_map, h]; rfl
  unfold Arch.arg
  rw [e]

variable {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (Std.U32 × Std.U32)} {atoms : Slice String}
  {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {sp sp' : Std.I64} {start : Std.Usize}
  {on_path on' : alloc.vec.Vec Std.U32} {first prev first' prev' : Std.U32}
  {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {o : mach_verify.segprod.Op}

/-- **T14-MAKEFUN, the machine half**: what a `CallRt MakeFun` the producer accepted returns (that it is
the source instruction's closure is `T14MakeFunSource.t14_makeFun_source`). The producer
emitted `Barrier{BAR_MAKE_FUN, [f], xreg_words n}`; and on every straight-line run into the call from
the ops it read, a call by `RowSem.makeFun` emits no event, leaves the world, and returns the closure
of `f`, of user arity `np - n` (`np` the parameter count `sigs` gives `f`), over the first `n` x
registers. -/
theorem t14_makeFun_call {W : Type} {safepoint} {t : BeamcCore.Opt.Target} {arch : Arch} {abi : Abi}
    {prog : Prog} {runtime : Runtime W}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .MakeFun safepoint) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub'))
    (ri : ∃ ri, BeamcCore.CertCheck.mach.reg_info t = ok ri ∧ mach_verify.segprod.regs_of ri = ok p.ri)
    (args : arch.cArgs = BeamcProofs.CertCheck.CutArgLoc.regArgs t) :
    ∃ (f : Std.U32) (n : Std.U64) (np fv : Std.U32) (j : Nat), j < pos.val ∧
      Straight mf.ops.val j pos.val ∧
      sigs.val[f.val]? = some (np, fv) ∧ n.val ≤ np.val ∧
      (∃ words ar1, mach_verify.segprod.xreg_words ar (UScalar.cast .U32 n) = ok (.Ok words, ar1) ∧
        ∃ ws roots imm, imm.val = [UScalar.cast .U64 f] ∧
          o = .Step (.Barrier mach_verify.linear.table.BAR_MAKE_FUN imm words roots) ws) ∧
      ∀ (st : Nat → MState) (s s' : State W) (tr : Trace) (w₁ : W),
        LineRun mf.ops.val st j pos.val → s.m = st pos.val →
        prog.funcAt (s.m.env.syms (.XEntry f)) = some f.val →
        RowSem.holds arch abi prog runtime .makeFun s tr w₁ s' →
        tr = [] ∧ w₁ = s.proc.world ∧
        ∃ index caps, prog.funIndexAt f.val = some index ∧ caps.length = n.val ∧
          ArgsRepr (heapView arch prog s) ((List.range n.val).map (fun i => xWord abi s i)) caps ∧
          FullRepr (heapView arch prog s') (s'.m.regs arch.retReg)
            (.fn (.local (prog.modAtom f.val) index (np.val - n.val)) caps) := by
  obtain ⟨-, -, a1, f, ha1, hf, a3, n, ha3, hn, -, a2, k, ha2, hk, np, fv, hsig, hnp, hkv, words, ar1,
    hx, ws, roots, imm, himm, ho⟩ := t14_makeFun h
  obtain ⟨j1, hj1, s1, v1⟩ := xentry_before_value hf
  obtain ⟨j2, hj2, s2, v2⟩ := const_before_value_straight hk
  obtain ⟨j3, hj3, s3, v3⟩ := count_before_value_straight hn
  have hs : Straight mf.ops.val (min j1 (min j2 j3)) pos.val := by
    rcases min_choice j1 (min j2 j3) with e | e
    · rw [e]; exact s1
    · rw [e]
      rcases min_choice j2 j3 with e | e
      · rw [e]; exact s2
      · rw [e]; exact s3
  refine ⟨f, n, np, fv, min j1 (min j2 j3), by omega, hs, hsig, hnp,
    ⟨words, ar1, hx, ws, roots, imm, himm, ho⟩, ?_⟩
  intro st s s' tr w₁ run hs link hold
  have r1 := v1 st (run.mono (by omega))
  have r2 := v2 st (run.mono (by omega))
  have r3 := v3 st (run.mono (by omega))
  rw [← hs] at r1 r2 r3
  have g1 := (arg_of_ri s.m ri args ha1).trans r1
  have g2 := (arg_of_ri s.m ri args ha2).trans r2
  have g3 := (arg_of_ri s.m ri args ha3).trans r3
  obtain ⟨htr, hw, f', index, caps, hfa, hidx, hlen, -, hcaps, hret, -⟩ := hold
  rw [g1, link] at hfa
  obtain rfl := Option.some.inj hfa
  have hc : caps.length = n.val := by rw [← hlen, g3]; rfl
  have hk' : (arch.arg s.m 2).toNat = np.val - n.val := by rw [g2, ← hkv]; rfl
  rw [hk'] at hret
  rw [hc] at hcaps
  exact ⟨htr, hw, index, caps, hidx, hc, hcaps, hret⟩

end BeamcProofs.RouteB.E2

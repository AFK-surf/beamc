import BeamcProofs.RouteB.E2.Control
import BeamcProofs.RouteB.E2.Barrier
import BeamcProofs.RouteB.E2.Apply
import BeamcProofs.RouteB.Checker.MachInv
import BeamcProofs.CertCheck.Coh
import BeamcProofs.CertCheck.ArenaOk
import BeamcProofs.CertCheck.AddSound
import BeamcProofs.CertCheck.PathValBridge
import BeamcProofs.Sim.MachEv

/-!
# E2 glue: what the machine does on L1's producer patterns (statement Draft, P1 12-14 20:54)

The producer half (`Control` / `Barrier` / `Apply`, #1618 / #1623 / #1627) says which segment
rows `segprod.one_op` emits for an op. This file states, per pattern, what the **machine**
(`MachEvStep` / `MachEv.Ends`) does from a state at that op, in the vocabulary the walk consumes:

* **steps** (T13): `StepEffect` over the segment arena (V2's `MachInv`), `Pins` kept;
* **ends** (T10, T4 edges): the end's words are `evalW` of the end's nodes at the reads before the
  op, so with `Coh` (`HoldsM.regs`: `RegHolds st r x → R.reg r = ρ x`) the returned / passed word
  is `ρ` of the checker's node (LV's `exit_sound`, rule 10, E 12-16 18:00);
* **barriers** (T7 / T8 / T9 `Send`): the machine's call outcome from the barrier's op to the op
  after it, the three cases P1 rules for rule 6: returned, raised (both resuming at the next op,
  live roots `Relocated` when the call collects), or no return (an `Ends` / `Halts` /
  `StackExit` inside). P1 composes it with `walk_coh`'s `bar` parameter.

Statement Draft: the proofs are `sorry` on this branch only; nothing here goes into a PR before
every `sorry` is gone.
-/

namespace BeamcProofs.RouteB.E2.Glue

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok spec_iff_ok)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {tbl : MachEv.AbiTable W} {runtime : Runtime W}

/-! ## The common context -/

/-- The producer's register roles are the architecture's (`mach::reg_info`): SP, `ctx`, the
return register, the argument registers. -/
structure RegsAgree (arch : MachEv.Arch) (ri : mach_verify.segprod.Regs) : Prop where
  sp : ri.sp.val = arch.spReg
  ctx : ri.ctx.val = arch.ctxReg
  cret : ri.cret.val = arch.retReg
  args : ri.args.val.map (·.val) = arch.cArgs
  ret0 : ri.rets.val[0]?.map (·.val) = some arch.retReg
  retNeCtx : arch.retReg ≠ arch.ctxReg
  retNeSp : arch.retReg ≠ arch.spReg

/-- The machine state `s` is at op `pos` of a running function whose ops are the producer's
`mf`. -/
structure At (prog : MachEv.Prog) (mf : BeamcCore.Mach.mach.PhysMachFunction) (s : State W)
    (pos : Std.Usize) : Prop where
  ops : prog.funcs[s.func]? = some mf.ops.val
  pc : s.m.pc = pos.val
  running : s.outcome = .running

/-- The producer's SP offset as the machine word `Pins` adds to the entry SP. -/
def spWord (sp : Std.I64) : BitVec 64 := BitVec.ofInt 64 sp.val

/-- The machine word of boxed-call argument `j` (`mach.rs` `arg_loc`): an argument register, then
the `ctx` x registers. Beyond them (`x_extra`, nparams → 256) once K2's `XEntryPost` reads it. -/
def argWord (arch : MachEv.Arch) (abi : MachEv.Abi) (s : State W) (j : Nat) : BitVec 64 :=
  match arch.cArgs[j]? with
  | some r => s.m.regs r
  | none => ctxWord abi s (.xReg (j - arch.cArgs.length))

/-! ## The words `ret_words` reads -/

theorem usub_val' {x y z : Std.Usize} (h : x - y = ok z) : z.val = x.val - y.val := by
  have e := UScalar.sub_equiv x y
  rw [h] at e
  simp at e; omega

/-- Word `j` of `ret_words`: return register `j`, past them `ctx` x register `j - rets.length`
(`xreg_word`), the arena threaded from `arenas[j]` to `arenas[j+1]`. -/
def LocWords (p : mach_verify.segprod.Prod) (regs : alloc.vec.Vec Std.U8) (s : Std.I64)
    (ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena) (ws : List Std.U32) : Prop :=
  ∃ arenas : List BeamcCore.Opt.ssa_sym.sym.Arena, arenas.length = ws.length + 1 ∧
    arenas[0]? = some ar ∧ arenas[ws.length]? = some ar' ∧
    ∀ j (hj : j < ws.length), ∃ a b, arenas[j]? = some a ∧ arenas[j + 1]? = some b ∧
      ((∃ r, regs.val[j]? = some r ∧ mach_verify.segprod.reg p a r s = ok (ws[j], b)) ∨
       (regs.val.length ≤ j ∧ ∃ k : Std.Usize, k.val = j - regs.val.length ∧
          mach_verify.segprod.xreg_word a k = ok (ws[j], b)))

theorem ret_words_loop_ok {p : mach_verify.segprod.Prod} {s : Std.I64} {n : Std.U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ws : alloc.vec.Vec Std.U32}
    (h : mach_verify.segprod.ret_words_loop p.ri.pool p.ri.args p.ri.rets p.ri.s0 p.ri.s1
      p.ri.sp p.ri.ctx p.ri.heap p.ri.cret p.ri.fs1 p.label_pos p.is_cut p.frame p.steps p.ends
      p.resolved p.exc_branches ar n s (alloc.vec.Vec.new Std.U32) 0#usize = ok (ar', ws)) :
    ws.val.length = n.val ∧ LocWords p p.ri.rets s ar ar' ws.val := by
  unfold mach_verify.segprod.ret_words_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (z : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32 × Std.Usize) =>
      z.2.1.val.length = z.2.2.val ∧ z.2.2.val ≤ n.val ∧ LocWords p p.ri.rets s ar z.1 z.2.1.val)
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32) =>
      y.2.val.length = n.val ∧ LocWords p p.ri.rets s ar y.1 y.2.val) ?_ ?_ _ _ ?_ h
  · rintro ⟨a1, ws1, j1⟩ ⟨a2, ws2, j2⟩ ⟨hlen, hle, arenas, alen, a0, alast, hall⟩ step
    dsimp only at hlen hle alen a0 alast hall ⊢
    unfold mach_verify.segprod.ret_words_loop.body at step
    obtain ⟨i8, hi8, step⟩ := (bind_eq_ok _ _ _).mp step
    have e8 : UScalar.cast .Usize n = i8 := by
      first | exact Result.ok_injective hi8 | (simp only [lift] at hi8; exact Result.ok_injective hi8)
    have v8 : i8.val = n.val := by rw [← e8]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    split at step
    · rename_i hlt
      have jl : j1.val < n.val := by
        have : j1.val < i8.val := by first | exact hlt | exact UScalar.lt_equiv.mp hlt | simpa using hlt
        omega
      obtain ⟨⟨a3, ws3⟩, hw, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j3, hj3, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have v3 := BeamcProofs.RouteB.E2.add1_val hj3
      -- the word: a register or an x register
      have word : ∃ x, ws3.val = ws1.val ++ [x] ∧
          ((∃ r, p.ri.rets.val[ws1.val.length]? = some r ∧ mach_verify.segprod.reg p a1 r s = ok (x, a3)) ∨
           (p.ri.rets.val.length ≤ ws1.val.length ∧ ∃ k : Std.Usize,
              k.val = ws1.val.length - p.ri.rets.val.length ∧
              mach_verify.segprod.xreg_word a1 k = ok (x, a3))) := by
        split at hw
        · rename_i hin
          obtain ⟨r, hr, hw⟩ := (bind_eq_ok _ _ _).mp hw
          obtain ⟨⟨x, a4⟩, hx, hw⟩ := (bind_eq_ok _ _ _).mp hw
          obtain ⟨o2, ho2, hw⟩ := (bind_eq_ok _ _ _).mp hw
          have e := Result.ok_injective hw
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          refine ⟨x, BeamcProofs.RouteB.E2.vec_push_val ho2, .inl ⟨r, ?_, hx⟩⟩
          rw [hlen]; exact BeamcProofs.RouteB.E2.vidx_some hr
        · rename_i hin
          obtain ⟨k, hk, hw⟩ := (bind_eq_ok _ _ _).mp hw
          obtain ⟨⟨x, a4⟩, hx, hw⟩ := (bind_eq_ok _ _ _).mp hw
          obtain ⟨o2, ho2, hw⟩ := (bind_eq_ok _ _ _).mp hw
          have e := Result.ok_injective hw
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have hge : p.ri.rets.val.length ≤ j1.val := by
            have : ¬ j1.val < p.ri.rets.val.length := by first | exact hin | simpa using hin
            omega
          refine ⟨x, BeamcProofs.RouteB.E2.vec_push_val ho2, .inr ⟨by omega, k, ?_, hx⟩⟩
          have := usub_val' hk
          simp [alloc.vec.Vec.len] at this
          omega
      obtain ⟨x, av, hword⟩ := word
      refine ⟨by rw [av, v3]; simp [hlen], by omega, arenas ++ [a3], ?_, ?_, ?_, ?_⟩
      · rw [av]; simp [alen]
      · rw [List.getElem?_append_left (by omega)]; exact a0
      · rw [av, List.getElem?_append_right (by simp; omega)]; simp [alen]
      · intro j hj
        rw [av] at hj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases ej : j = ws1.val.length
        · subst ej
          refine ⟨a1, a3, ?_, ?_, ?_⟩
          · rw [List.getElem?_append_left (by omega)]; exact alast
          · rw [List.getElem?_append_right (by omega)]; simp [alen]
          · simp only [av, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem_singleton]
            exact hword
        · have hj' : j < ws1.val.length := by omega
          obtain ⟨a, b, ha, hb, hr⟩ := hall j hj'
          refine ⟨a, b, ?_, ?_, ?_⟩
          · rw [List.getElem?_append_left (by omega)]; exact ha
          · rw [List.getElem?_append_left (by omega)]; exact hb
          · simp only [av, List.getElem_append_left hj']
            exact hr
    · rename_i hge
      have e := Result.ok_injective step
      cases e
  · rintro ⟨a1, ws1, j1⟩ ⟨a2, ws2⟩ ⟨hlen, hle, hws⟩ step
    dsimp only at hlen hle hws ⊢
    unfold mach_verify.segprod.ret_words_loop.body at step
    obtain ⟨i8, hi8, step⟩ := (bind_eq_ok _ _ _).mp step
    have e8 : UScalar.cast .Usize n = i8 := by
      first | exact Result.ok_injective hi8 | (simp only [lift] at hi8; exact Result.ok_injective hi8)
    have v8 : i8.val = n.val := by rw [← e8]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have : n.val ≤ j1.val := by
        have : ¬ j1.val < i8.val := by first | exact hge | simpa using hge
        omega
      exact ⟨by omega, hws⟩
  · exact ⟨rfl, by simp, [ar], rfl, rfl, rfl, fun j hj => by simp at hj⟩

theorem arg_words_loop_ok {p : mach_verify.segprod.Prod} {s : Std.I64} {n : Std.U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ws : alloc.vec.Vec Std.U32}
    (h : mach_verify.segprod.arg_words_loop p.ri.pool p.ri.args p.ri.args p.ri.s0 p.ri.s1
      p.ri.sp p.ri.ctx p.ri.heap p.ri.cret p.ri.fs1 p.label_pos p.is_cut p.frame p.steps p.ends
      p.resolved p.exc_branches ar n s (alloc.vec.Vec.new Std.U32) 0#usize = ok (ar', ws)) :
    ws.val.length = n.val ∧ LocWords p p.ri.args s ar ar' ws.val := by
  unfold mach_verify.segprod.arg_words_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (z : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32 × Std.Usize) =>
      z.2.1.val.length = z.2.2.val ∧ z.2.2.val ≤ n.val ∧ LocWords p p.ri.args s ar z.1 z.2.1.val)
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32) =>
      y.2.val.length = n.val ∧ LocWords p p.ri.args s ar y.1 y.2.val) ?_ ?_ _ _ ?_ h
  · rintro ⟨a1, ws1, j1⟩ ⟨a2, ws2, j2⟩ ⟨hlen, hle, arenas, alen, a0, alast, hall⟩ step
    dsimp only at hlen hle alen a0 alast hall ⊢
    unfold mach_verify.segprod.arg_words_loop.body at step
    obtain ⟨i8, hi8, step⟩ := (bind_eq_ok _ _ _).mp step
    have e8 : UScalar.cast .Usize n = i8 := by
      first | exact Result.ok_injective hi8 | (simp only [lift] at hi8; exact Result.ok_injective hi8)
    have v8 : i8.val = n.val := by rw [← e8]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    split at step
    · rename_i hlt
      have jl : j1.val < n.val := by
        have : j1.val < i8.val := by first | exact hlt | exact UScalar.lt_equiv.mp hlt | simpa using hlt
        omega
      obtain ⟨⟨a3, ws3⟩, hw, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j3, hj3, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have v3 := BeamcProofs.RouteB.E2.add1_val hj3
      -- the word: a register or an x register
      have word : ∃ x, ws3.val = ws1.val ++ [x] ∧
          ((∃ r, p.ri.args.val[ws1.val.length]? = some r ∧ mach_verify.segprod.reg p a1 r s = ok (x, a3)) ∨
           (p.ri.args.val.length ≤ ws1.val.length ∧ ∃ k : Std.Usize,
              k.val = ws1.val.length - p.ri.args.val.length ∧
              mach_verify.segprod.xreg_word a1 k = ok (x, a3))) := by
        split at hw
        · rename_i hin
          obtain ⟨r, hr, hw⟩ := (bind_eq_ok _ _ _).mp hw
          obtain ⟨⟨x, a4⟩, hx, hw⟩ := (bind_eq_ok _ _ _).mp hw
          obtain ⟨o2, ho2, hw⟩ := (bind_eq_ok _ _ _).mp hw
          have e := Result.ok_injective hw
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          refine ⟨x, BeamcProofs.RouteB.E2.vec_push_val ho2, .inl ⟨r, ?_, hx⟩⟩
          rw [hlen]; exact BeamcProofs.RouteB.E2.vidx_some hr
        · rename_i hin
          obtain ⟨k, hk, hw⟩ := (bind_eq_ok _ _ _).mp hw
          obtain ⟨⟨x, a4⟩, hx, hw⟩ := (bind_eq_ok _ _ _).mp hw
          obtain ⟨o2, ho2, hw⟩ := (bind_eq_ok _ _ _).mp hw
          have e := Result.ok_injective hw
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have hge : p.ri.args.val.length ≤ j1.val := by
            have : ¬ j1.val < p.ri.args.val.length := by first | exact hin | simpa using hin
            omega
          refine ⟨x, BeamcProofs.RouteB.E2.vec_push_val ho2, .inr ⟨by omega, k, ?_, hx⟩⟩
          have := usub_val' hk
          simp [alloc.vec.Vec.len] at this
          omega
      obtain ⟨x, av, hword⟩ := word
      refine ⟨by rw [av, v3]; simp [hlen], by omega, arenas ++ [a3], ?_, ?_, ?_, ?_⟩
      · rw [av]; simp [alen]
      · rw [List.getElem?_append_left (by omega)]; exact a0
      · rw [av, List.getElem?_append_right (by simp; omega)]; simp [alen]
      · intro j hj
        rw [av] at hj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases ej : j = ws1.val.length
        · subst ej
          refine ⟨a1, a3, ?_, ?_, ?_⟩
          · rw [List.getElem?_append_left (by omega)]; exact alast
          · rw [List.getElem?_append_right (by omega)]; simp [alen]
          · simp only [av, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem_singleton]
            exact hword
        · have hj' : j < ws1.val.length := by omega
          obtain ⟨a, b, ha, hb, hr⟩ := hall j hj'
          refine ⟨a, b, ?_, ?_, ?_⟩
          · rw [List.getElem?_append_left (by omega)]; exact ha
          · rw [List.getElem?_append_left (by omega)]; exact hb
          · simp only [av, List.getElem_append_left hj']
            exact hr
    · rename_i hge
      have e := Result.ok_injective step
      cases e
  · rintro ⟨a1, ws1, j1⟩ ⟨a2, ws2⟩ ⟨hlen, hle, hws⟩ step
    dsimp only at hlen hle hws ⊢
    unfold mach_verify.segprod.arg_words_loop.body at step
    obtain ⟨i8, hi8, step⟩ := (bind_eq_ok _ _ _).mp step
    have e8 : UScalar.cast .Usize n = i8 := by
      first | exact Result.ok_injective hi8 | (simp only [lift] at hi8; exact Result.ok_injective hi8)
    have v8 : i8.val = n.val := by rw [← e8]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have : n.val ≤ j1.val := by
        have : ¬ j1.val < i8.val := by first | exact hge | simpa using hge
        omega
      exact ⟨by omega, hws⟩
  · exact ⟨rfl, by simp, [ar], rfl, rfl, rfl, fun j hj => by simp at hj⟩

/-! ## What the word nodes evaluate to -/

/-- A register read (`reg`, neither `ctx` nor SP) is the `InReg` leaf of the register: at reads
`R` its word is `R.reg r`, in any later arena without overflow. -/
theorem reg_eval {p : mach_verify.segprod.Prod} {a b : BeamcCore.Opt.ssa_sym.sym.Arena} {r : Std.U8}
    {s : Std.I64} {x : Std.U32} (hreg : mach_verify.segprod.reg p a r s = ok (x, b))
    (nc : ¬ r = p.ri.ctx) (ns : ¬ r = p.ri.sp) {T : BeamcCore.Opt.ssa_sym.sym.Arena}
    (pre : b.nodes.val <+: T.nodes.val) (bo : b.overflow = false) {E : WEnv} {ρ : Nat → BitVec 64}
    (R : Reads) : evalW (wArena T) E ρ R (x.val + 1) x.val = R.reg r.val := by
  unfold mach_verify.segprod.reg at hreg
  simp only [nc, ns, ↓reduceIte] at hreg
  obtain ⟨i1, hi1, hreg⟩ := (bind_eq_ok _ _ _).mp hreg
  obtain ⟨nd, hnd, hreg⟩ := (bind_eq_ok _ _ _).mp hreg
  obtain ⟨-, hn, -⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hreg
  rcases hn with hov | hn
  · rw [bo] at hov; cases hov
  have e1 : UScalar.cast .U32 r = i1 := by
    first | exact Result.ok_injective hi1 | (simp only [lift] at hi1; exact Result.ok_injective hi1)
  have v1 : i1.val = r.val := by rw [← e1]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  unfold certcheck_mach.in_reg at hnd
  obtain ⟨m1, hm1, hnd⟩ := (bind_eq_ok _ _ _).mp hnd
  obtain ⟨k1, hk1, hnd⟩ := (bind_eq_ok _ _ _).mp hnd
  cases Result.ok_injective hnd
  have rlt : r.val < 256 := r.hBounds
  have vm : m1.val = r.val := by
    obtain ⟨act, comp, eqn⟩ := (spec_iff_ok _ _).mp
      (U32.rem_spec i1 (y := certcheck_mach.IN_REG_LIMIT) (by simp [certcheck_mach.IN_REG_LIMIT]))
    have same := Result.ok_injective (comp.symm.trans hm1)
    subst same
    rw [eqn, v1]
    simp [certcheck_mach.IN_REG_LIMIT]; omega
  have vk : k1.val = 509607936 + r.val := by
    have e := UScalar.add_equiv certcheck_mach.OPQ_IN_REG m1
    rw [hk1] at e
    rw [e.2.1, vm]; simp [certcheck_mach.OPQ_IN_REG]
  have hT : T.nodes.val[x.val]? = some (.Opaque k1 ssa_sym.sym.NONE ssa_sym.sym.NONE) :=
    BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hn
  have hw : (wArena T)[x.val]? = some (.InReg ⟨BitVec.ofNat 32 r.val⟩) := by
    rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hT]
    have h0 : ¬ 509607936 + r.val = 61863 := by omega
    have h1 : r.val < 65536 := by omega
    simp [ofExtractedLeaf, decodeLeaf, vk, ssa_sym.sym.NONE, U32.rMax, h0, h1]
  show evalNode (wArena T) E ρ R _ x.val (wArena T)[x.val]? = _
  rw [hw]
  have hu : u (⟨BitVec.ofNat 32 r.val⟩ : Std.U32) = r.val := by
    simp only [u, UScalar.val]; simp; omega
  simp only [evalNode]
  rw [hu]

/-- An x register read (`xreg_word k`, `k < 16`) is the 8-byte `InMem` leaf at `ctx + 0x68 + 8k`:
the leaf's address node has the word `E.ctx + 0x68 + 8k` under any coherent ρ of a later arena. -/
theorem xreg_eval {a b : BeamcCore.Opt.ssa_sym.sym.Arena} {k : Std.Usize} {x : Std.U32}
    (h : mach_verify.segprod.xreg_word a k = ok (x, b)) (k16 : k.val < 16)
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (pre : b.nodes.val <+: T.nodes.val) (bo : b.overflow = false)
    {E : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena T) E ρ)
    (small : T.nodes.val.length ≤ 4294967295) :
    ∃ ad : Std.U32, (wArena T)[x.val]? = some (.InMem ad 8#u8) ∧
      ρ ad.val = E.ctx + BitVec.ofNat 64 (104 + 8 * k.val) := by
  unfold mach_verify.segprod.xreg_word at h
  obtain ⟨⟨c, ar1⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨kk, ar2⟩, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ad, ar3⟩, had, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have I4 := BeamcProofs.CertCheck.ArenaOk.intern_ok h
  have I2 := BeamcProofs.CertCheck.ArenaOk.intern_ok (by unfold ssa_sym.sym.Arena.imm at hk; exact hk)
  have I1 := BeamcProofs.CertCheck.ArenaOk.intern_ok hc
  have A := BeamcProofs.CertCheck.AddSound.add_sound (ρ := ρ) had
  have o3 : ar3.overflow = false := by
    cases e : ar3.overflow
    · rfl
    · rw [I4.2.2 e] at bo; cases bo
  have o2 : ar2.overflow = false := by
    cases e : ar2.overflow
    · rfl
    · rw [A.2.1 e] at o3; cases o3
  have o1 : ar1.overflow = false := by
    cases e : ar1.overflow
    · rfl
    · rw [I2.2.2 e] at o2; cases o2
  have p3T : ar3.nodes.val <+: T.nodes.val := I4.1.trans pre
  have p2T : ar2.nodes.val <+: T.nodes.val := A.1.trans p3T
  have p1T : ar1.nodes.val <+: T.nodes.val := I2.1.trans p2T
  have hcT : T.nodes.val[c.val]? = some .Ctx := by
    rcases I1.2.1 with e | e
    · rw [o1] at e; cases e
    · exact BeamcProofs.CertCheck.AddSound.prefix_getElem? p1T e
  have hkT : T.nodes.val[kk.val]? = some (.Imm i5) := by
    rcases I2.2.1 with e | e
    · rw [o2] at e; cases e
    · exact BeamcProofs.CertCheck.AddSound.prefix_getElem? p2T e
  have ρc : ρ c.val = E.ctx := pv.ctx _ (BeamcProofs.CertCheck.PathValBridge.w_of hcT)
  have ρk : ρ kk.val = BitVec.ofNat 64 i5.val := pv.imm _ _ (BeamcProofs.CertCheck.PathValBridge.w_of hkT)
  have v5 : i5.val = 104 + 8 * k.val := by
    have h1 : UScalar.hcast .I32 k = i1 := by
      first | exact Result.ok_injective hi1 | (simp only [lift] at hi1; exact Result.ok_injective hi1)
    have h4 : IScalar.hcast .U32 i3 = i4 := by
      first | exact Result.ok_injective hi4 | (simp only [lift] at hi4; exact Result.ok_injective hi4)
    have h5 : UScalar.cast .U64 i4 = i5 := by
      first | exact Result.ok_injective hi5 | (simp only [lift] at hi5; exact Result.ok_injective hi5)
    have v1 : i1.val = k.val := by
      rw [← h1, UScalar.hcast_val_eq]; simp only [Int.bmod]; simp [IScalarTy.numBits]; split <;> omega
    obtain ⟨a2, c2, e2⟩ := (spec_iff_ok _ _).mp (I32.mul_spec (x := 8#i32) (y := i1)
      (by have := v1; simp [I32.min, I32.numBits] at *; omega)
      (by have := v1; simp [I32.max, I32.numBits] at *; omega))
    have := Result.ok_injective (c2.symm.trans hi2); subst this
    obtain ⟨a3, c3, e3⟩ := (spec_iff_ok _ _).mp (I32.add_spec (x := abi.CTX_OFF_X_REGS) (y := a2)
      (by have := v1; simp [I32.min, I32.numBits, abi.CTX_OFF_X_REGS] at *; omega)
      (by have := v1; simp [I32.max, I32.numBits, abi.CTX_OFF_X_REGS] at *; omega))
    have := Result.ok_injective (c3.symm.trans hi3); subst this
    subst h4 h5
    rw [UScalar.cast_val_eq, IScalar.hcast_val_eq]
    have := v1
    simp [abi.CTX_OFF_X_REGS] at *
    omega
  have ρad : ρ ad.val = ρ c.val + ρ kk.val := by
    have := A.2.2 T (BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal pv small) p3T o3
    simpa [BeamcProofs.CertCheck.AddSound.sgn] using this
  unfold certcheck_mach.in_mem at hn
  obtain ⟨j1, hj1, hn⟩ := (bind_eq_ok _ _ _).mp hn
  obtain ⟨j2, hj2, hn⟩ := (bind_eq_ok _ _ _).mp hn
  cases Result.ok_injective hn
  have vj : j2.val = 506462208 + 8 := by
    have e1 : UScalar.cast .U32 (8#u8 : Std.U8) = j1 := by
      first | exact Result.ok_injective hj1 | (simp only [lift] at hj1; exact Result.ok_injective hj1)
    have v1 : j1.val = 8 := by rw [← e1, UScalar.cast_val_eq]; simp
    have e := UScalar.add_equiv certcheck_mach.OPQ_IN_MEM j1
    rw [hj2] at e
    rw [e.2.1, v1]; simp [certcheck_mach.OPQ_IN_MEM]
  have hxT : T.nodes.val[x.val]? = some (.Opaque j2 ad ssa_sym.sym.NONE) := by
    rcases I4.2.1 with e | e
    · rw [bo] at e; cases e
    · exact BeamcProofs.CertCheck.AddSound.prefix_getElem? pre e
  refine ⟨ad, ?_, by rw [ρad, ρc, ρk, v5]⟩
  rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hxT]
  simp [ofExtractedLeaf, decodeLeaf, vj, ssa_sym.sym.NONE, U32.rMax]
  rfl

/-! ## T10: exits -/

/-- **T10 `Ret`, the returned word.** The segment ends `Return vals`; with one return value, its
node evaluates at the reads before the op (any coherent ρ) to the machine's return register, the
word `ret` / `retTop` return. -/
theorem ret_word {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs atoms} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {sp : Std.I64}
    {start on_path first prev sub o p' ar' sp' on' first' prev' sub'}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Ret pos sp start on_path first prev sub =
      ok (.Ok o, p', ar', sp', on', first', prev', sub'))
    (ra : RegsAgree arch p.ri) (n1 : mf.nrets.val = 1) (noOvf : ar'.overflow = false)
    {s : State W} {E : WEnv} {ρ : Nat → BitVec 64} :
    ∃ vals i, p'.ends.val = p.ends.val ++ [(i, .Return vals)] ∧
      ∃ v, vals.val = [v] ∧
        s.m.regs arch.retReg = evalW (wArena ar') E ρ (Reads.ofState s.m) (v.val + 1) v.val := by
  obtain ⟨-, -, vals, hrw, i, hend⟩ := BeamcProofs.RouteB.E2.one_op_ret h
  refine ⟨vals, i, hend, ?_⟩
  unfold mach_verify.segprod.ret_words at hrw
  obtain ⟨i0, hi0, hrw⟩ := (bind_eq_ok _ _ _).mp hrw
  obtain ⟨i2, hi2, hrw⟩ := (bind_eq_ok _ _ _).mp hrw
  split at hrw
  · cases Result.ok_injective hrw
  obtain ⟨⟨ar1, out⟩, hl, hrw⟩ := (bind_eq_ok _ _ _).mp hrw
  have e := Result.ok_injective hrw
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, har⟩ := e
  subst ar1
  obtain ⟨hlen, arenas, alen, a0, alast, hall⟩ := ret_words_loop_ok hl
  rw [n1] at hlen
  obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hlen
  refine ⟨v, hv, ?_⟩
  obtain ⟨a, b, ha, hb, hw⟩ := hall 0 (by omega)
  rw [hv] at alast
  simp only [List.length_singleton] at alast
  rw [alast] at hb; cases hb
  have r0 := ra.ret0
  rcases hw with ⟨r, hr, hreg⟩ | ⟨hle, -⟩
  · rw [hr] at r0
    simp only [Option.map_some, Option.some.injEq] at r0
    simp only [hv, List.getElem_cons_zero] at hreg
    unfold mach_verify.segprod.reg at hreg
    have nc : ¬ r = p.ri.ctx := by intro e; apply ra.retNeCtx; rw [← r0, e, ra.ctx]
    have ns : ¬ r = p.ri.sp := by intro e; apply ra.retNeSp; rw [← r0, e, ra.sp]
    simp only [nc, ns, ↓reduceIte] at hreg
    obtain ⟨i1, hi1, hreg⟩ := (bind_eq_ok _ _ _).mp hreg
    obtain ⟨nd, hnd, hreg⟩ := (bind_eq_ok _ _ _).mp hreg
    obtain ⟨-, hn, -⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hreg
    rcases hn with hov | hn
    · rw [noOvf] at hov; cases hov
    have e1 : UScalar.cast .U32 r = i1 := by
      first | exact Result.ok_injective hi1 | (simp only [lift] at hi1; exact Result.ok_injective hi1)
    have v1 : i1.val = r.val := by rw [← e1]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    unfold certcheck_mach.in_reg at hnd
    obtain ⟨m1, hm1, hnd⟩ := (bind_eq_ok _ _ _).mp hnd
    obtain ⟨k1, hk1, hnd⟩ := (bind_eq_ok _ _ _).mp hnd
    cases Result.ok_injective hnd
    have vm : m1.val = r.val := by
      obtain ⟨act, comp, eqn⟩ := (spec_iff_ok _ _).mp
        (U32.rem_spec i1 (y := certcheck_mach.IN_REG_LIMIT) (by simp [certcheck_mach.IN_REG_LIMIT]))
      have same := Result.ok_injective (comp.symm.trans hm1)
      subst same
      rw [eqn, v1]
      have : r.val < 256 := r.hBounds
      simp [certcheck_mach.IN_REG_LIMIT]; omega
    have vk : k1.val = 509607936 + r.val := by
      have e := UScalar.add_equiv certcheck_mach.OPQ_IN_REG m1
      rw [hk1] at e
      rw [e.2.1, vm]; simp [certcheck_mach.OPQ_IN_REG]
    have rlt : r.val < 256 := r.hBounds
    have hw : (wArena ar')[v.val]? = some (.InReg ⟨BitVec.ofNat 32 r.val⟩) := by
      rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hn]
      have h0 : ¬ 509607936 + r.val = 61863 := by omega
      have h1 : r.val < 65536 := by omega
      simp [ofExtractedLeaf, decodeLeaf, vk, ssa_sym.sym.NONE, U32.rMax, h0, h1]
    have hu : u (⟨BitVec.ofNat 32 r.val⟩ : Std.U32) = arch.retReg := by
      rw [← r0]; simp only [u, UScalar.val]; simp; omega
    show s.m.regs arch.retReg = evalNode (wArena ar') E ρ (Reads.ofState s.m) _ v.val (wArena ar')[v.val]?
    rw [hw]
    simp only [evalNode, Reads.ofState]
    rw [hu]
  · have := ra.ret0
    cases hr : p.ri.rets.val[0]? with
    | none => rw [hr] at this; cases this
    | some _ =>
      have := (List.getElem?_eq_some_iff.mp hr).1
      omega

/-- **T10 `Ret`, with `Coh`** (the shape LV's `exit_sound` reads): the checker's node `x` that its
register table gives the return register is the returned word. -/
theorem ret_word_coh {R : Reads} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (hc : BeamcProofs.CertCheck.Coh.Coh R ar st E ρ φ)
    {s : State W} (hR : R = Reads.ofState s.m) {x : Nat} (hx : RegHolds st arch.retReg x) :
    s.m.regs arch.retReg = ρ x := by
  subst hR; exact hc.hm.regs _ _ hx

/-- One producer word step grows the arena: a prefix, and overflow stays. -/
def Grows (a b : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  a.nodes.val <+: b.nodes.val ∧ (a.overflow = true → b.overflow = true)

theorem Grows.trans {a b c : BeamcCore.Opt.ssa_sym.sym.Arena} (h1 : Grows a b) (h2 : Grows b c) :
    Grows a c := ⟨h1.1.trans h2.1, fun e => h2.2 (h1.2 e)⟩

theorem Grows.refl (a : BeamcCore.Opt.ssa_sym.sym.Arena) : Grows a a := ⟨List.prefix_refl _, id⟩

theorem intern_grows {a b : BeamcCore.Opt.ssa_sym.sym.Arena} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    {x : Std.U32} (h : ssa_sym.sym.Arena.intern a n = ok (x, b)) : Grows a b :=
  let I := BeamcProofs.CertCheck.ArenaOk.intern_ok h
  ⟨I.1, I.2.2⟩

theorem reg_grows {p : mach_verify.segprod.Prod} {a b : BeamcCore.Opt.ssa_sym.sym.Arena} {r : Std.U8}
    {s : Std.I64} {x : Std.U32} (hreg : mach_verify.segprod.reg p a r s = ok (x, b))
    (nc : ¬ r = p.ri.ctx) (ns : ¬ r = p.ri.sp) : Grows a b := by
  unfold mach_verify.segprod.reg at hreg
  simp only [nc, ns, ↓reduceIte] at hreg
  obtain ⟨_, -, hreg⟩ := (bind_eq_ok _ _ _).mp hreg
  obtain ⟨_, -, hreg⟩ := (bind_eq_ok _ _ _).mp hreg
  exact intern_grows hreg

theorem xreg_grows {a b : BeamcCore.Opt.ssa_sym.sym.Arena} {k : Std.Usize} {x : Std.U32}
    (h : mach_verify.segprod.xreg_word a k = ok (x, b)) : Grows a b := by
  unfold mach_verify.segprod.xreg_word at h
  obtain ⟨⟨c, ar1⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨kk, ar2⟩, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ad, ar3⟩, had, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have A := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) had
  exact (intern_grows hc).trans ((intern_grows (by unfold ssa_sym.sym.Arena.imm at hk; exact hk)).trans
    (Grows.trans ⟨A.1, A.2.1⟩ (intern_grows h)))

/-- Along `LocWords` over registers other than `ctx` / SP, every arena grows into the last. -/
theorem locWords_grows {p : mach_verify.segprod.Prod} {regs : alloc.vec.Vec Std.U8} {s : Std.I64}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ws : List Std.U32}
    (rn : ∀ r ∈ regs.val, ¬ r = p.ri.ctx ∧ ¬ r = p.ri.sp)
    {arenas : List BeamcCore.Opt.ssa_sym.sym.Arena} (alen : arenas.length = ws.length + 1)
    (alast : arenas[ws.length]? = some ar')
    (hall : ∀ j (hj : j < ws.length), ∃ a b, arenas[j]? = some a ∧ arenas[j + 1]? = some b ∧
      ((∃ r, regs.val[j]? = some r ∧ mach_verify.segprod.reg p a r s = ok (ws[j], b)) ∨
       (regs.val.length ≤ j ∧ ∃ k : Std.Usize, k.val = j - regs.val.length ∧
          mach_verify.segprod.xreg_word a k = ok (ws[j], b)))) :
    ∀ d j (b : BeamcCore.Opt.ssa_sym.sym.Arena), j + d = ws.length → arenas[j]? = some b → Grows b ar' := by
  intro d
  induction d with
  | zero =>
    intro j b hj hb
    simp at hj; subst hj
    rw [alast] at hb; cases hb; exact Grows.refl _
  | succ d ih =>
    intro j b hj hb
    obtain ⟨a, c, ha, hc, hw⟩ := hall j (by omega)
    rw [hb] at ha; cases ha
    have g : Grows b c := by
      rcases hw with ⟨r, hr, hreg⟩ | ⟨-, k, -, hx⟩
      · have := rn r (List.mem_of_getElem? hr)
        exact reg_grows hreg this.1 this.2
      · exact xreg_grows hx
    exact g.trans (ih (j + 1) c (by omega) hc)

/-- **T10 `TailJmpFunc f`, the passed words.** The segment ends `TailCall (Direct f) [] args` with
`args.length = sigs[f].1`. Argument `j` below the argument registers is the `InReg` leaf of
`args[j]` (its word at reads `R` is `R.reg args[j]`, the machine word `tailFunc` hands `f`), past
them the 8-byte `InMem` leaf at `ctx + 0x68 + 8 (j - nargs)` (`ctx` x register `j - nargs`, the
address's word under any coherent ρ). -/
theorem tailJmpFunc_words {p : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs atoms} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pos : Std.Usize} {sp : Std.I64} {func : Std.U32}
    {start on_path first prev sub o p' ar' sp' on' first' prev' sub'}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpFunc func) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub'))
    (rn : ∀ r ∈ p.ri.args.val, ¬ r = p.ri.ctx ∧ ¬ r = p.ri.sp)
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295)
    {E : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar') E ρ) (R : Reads) :
    ∃ np nr, sigs.val[func.val]? = some (np, nr) ∧
    ∃ args i, p'.ends.val = p.ends.val ++
        [(i, .TailCall (.Direct func) (alloc.vec.Vec.new Std.U64) args)] ∧
      args.val.length = np.val ∧
      ∀ j (hj : j < args.val.length),
        (∃ r, p.ri.args.val[j]? = some r ∧
          evalW (wArena ar') E ρ R (args.val[j].val + 1) args.val[j].val = R.reg r.val) ∨
        (p.ri.args.val.length ≤ j ∧ ∃ ad : Std.U32,
          (wArena ar')[args.val[j].val]? = some (.InMem ad 8#u8) ∧
          ρ ad.val = E.ctx + BitVec.ofNat 64 (104 + 8 * (j - p.ri.args.val.length))) := by
  obtain ⟨-, -, np, nr, hsig, args, haw, i, hend⟩ := BeamcProofs.RouteB.E2.one_op_tailJmpFunc h
  refine ⟨np, nr, hsig, args, i, hend, ?_⟩
  unfold mach_verify.segprod.arg_words at haw
  obtain ⟨i0, hi0, haw⟩ := (bind_eq_ok _ _ _).mp haw
  obtain ⟨i2, hi2, haw⟩ := (bind_eq_ok _ _ _).mp haw
  split at haw
  · cases Result.ok_injective haw
  rename_i hle
  obtain ⟨⟨ar1, out⟩, hl, haw⟩ := (bind_eq_ok _ _ _).mp haw
  have e := Result.ok_injective haw
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, har⟩ := e
  subst ar1
  obtain ⟨hlen, arenas, alen, a0, alast, hall⟩ := arg_words_loop_ok hl
  refine ⟨hlen, fun j hj => ?_⟩
  obtain ⟨a, b, ha, hb, hw⟩ := hall j hj
  have gb : Grows b ar' := locWords_grows (ar := ar) rn alen alast hall (np.val - (j + 1)) (j + 1) b (by omega) hb
  have bo : b.overflow = false := by
    cases e : b.overflow
    · rfl
    · rw [gb.2 e] at noOvf; cases noOvf
  rcases hw with ⟨r, hr, hreg⟩ | ⟨hge, k, hk, hx⟩
  · have := rn r (List.mem_of_getElem? hr)
    exact .inl ⟨r, hr, reg_eval hreg this.1 this.2 gb.1 bo R⟩
  · refine .inr ⟨hge, ?_⟩
    have k16 : k.val < 16 := by
      have e0 : UScalar.cast .Usize np = i0 := by
        first | exact Result.ok_injective hi0 | (simp only [lift] at hi0; exact Result.ok_injective hi0)
      have v0 : i0.val = np.val := by rw [← e0]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      have v2 := BeamcProofs.RouteB.E2.uadd_val' hi2
      have : ¬ i0.val > i2.val := by first | exact hle | simpa using hle
      simp [alloc.vec.Vec.len, abi.CTX_X_REG_COUNT] at v2
      omega
    obtain ⟨ad, hadT, hρ⟩ := xreg_eval hx k16 gb.1 bo pv small
    exact ⟨ad, hadT, by rw [hρ, hk]⟩

/-- **T10 `Trap`**: the machine's only edge at a `Trap` is to `fault` (`MachEvStep.trap`), which
has no edge and no end: the segment's `Unreachable` end is never followed by a run that goes on. -/
theorem trap_faults {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize} {s : State W}
    (at_ : At prog mf s pos) (op : mf.ops.val[pos.val]? = some .Trap) {tr s'}
    (st : MachEvStep arch abi prog tbl runtime s tr s') :
    tr = [] ∧ s'.outcome = .fault := by
  have hop : prog.opAt s.func s.m.pc = some .Trap := by
    simp [MachEv.Prog.opAt, at_.ops, at_.pc, op]
  have hpc : mf.ops.val[s.m.pc]? = some .Trap := by rw [at_.pc]; exact op
  cases st with
  | localOp hr hf hs hk =>
    rw [at_.ops] at hf; cases hf
    cases hs <;> simp_all
  | rtCall hr hc _ _ => simp [MachEv.AbiTable.calleeAt, hop] at hc
  | trap => exact ⟨rfl, rfl⟩
  | _ => simp_all

/-! ## T4: edges -/

theorem opAt_of {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize} {s : State W}
    (at_ : At prog mf s pos) {op : beamc_core.mach.MachOp} (h : mf.ops.val[pos.val]? = some op) :
    prog.opAt s.func s.m.pc = some op := by
  simp [MachEv.Prog.opAt, at_.ops, at_.pc, h]

theorem reads_goto (m : BeamcProofs.Sim.MState) (k : Nat) :
    Reads.ofState (m.goto k) = Reads.ofState m := rfl

theorem reads_adv (m : BeamcProofs.Sim.MState) : Reads.ofState m.adv = Reads.ofState m := rfl

theorem condition_ofState (m : BeamcProofs.Sim.MState) (c : beamc_core.mach.Cond) :
    (Reads.ofState m).condition c = m.condition c := by
  cases c <;> rfl

/-- **T4 `Jmp L`**: the machine's step goes to a `Label L` op and keeps every read. -/
theorem jmp_step {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize} {label : Std.U32}
    {s : State W} (at_ : At prog mf s pos) (op : mf.ops.val[pos.val]? = some (.Jmp label)) {tr s'}
    (st : MachEvStep arch abi prog tbl runtime s tr s') :
    tr = [] ∧ s'.func = s.func ∧ mf.ops.val[s'.m.pc]? = some (.Label label) ∧
      Reads.ofState s'.m = Reads.ofState s.m := by
  have hop := opAt_of at_ op
  have hpc : mf.ops.val[s.m.pc]? = some (.Jmp label) := by rw [at_.pc]; exact op
  cases st with
  | localOp hr hf hs hk =>
    rw [at_.ops] at hf; cases hf
    cases hs <;> simp_all [LabelAt, MState.goto, Reads.ofState]
  | rtCall hr hc _ _ => simp [MachEv.AbiTable.calleeAt, hop] at hc
  | _ => simp_all

/-- **T4 a `Label`** (fall-through): the machine's step goes to the next op and keeps every read. -/
theorem label_step {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize} {l : Std.U32}
    {s : State W} (at_ : At prog mf s pos) (op : mf.ops.val[pos.val]? = some (.Label l)) {tr s'}
    (st : MachEvStep arch abi prog tbl runtime s tr s') :
    tr = [] ∧ s'.func = s.func ∧ s'.m.pc = pos.val + 1 ∧ Reads.ofState s'.m = Reads.ofState s.m := by
  have hop := opAt_of at_ op
  have hpos := at_.pc
  have hpc : mf.ops.val[s.m.pc]? = some (.Label l) := by rw [at_.pc]; exact op
  cases st with
  | localOp hr hf hs hk =>
    rw [at_.ops] at hf; cases hf
    cases hs <;> simp_all [MState.adv, Reads.ofState]
  | rtCall hr hc _ _ => simp [MachEv.AbiTable.calleeAt, hop] at hc
  | _ => simp_all

/-- **T4 `Jcc cond L`, the branch**: the producer's branch node `c = SetCC(cond, InFlags, InFlags)`
evaluates at the reads before the op to the condition the machine takes: the step goes to a
`Label L` op when it is `1`, to the next op when it is `0`, and keeps every read. -/
theorem jcc_step {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pos : Std.Usize} {cond : beamc_core.mach.Cond} {label : Std.U32} {c f : Std.U32} {code : Std.U8}
    (hc : ar'.nodes.val[c.val]? = some (.SetCC code f f)) (hcode : ssa_sym.sym.cond_code cond = ok code)
    (hf : (wArena ar')[f.val]? = some .InFlags)
    {s : State W} (at_ : At prog mf s pos) (op : mf.ops.val[pos.val]? = some (.Jcc cond label))
    {E : WEnv} {ρ : Nat → BitVec 64} {tr s'} (st : MachEvStep arch abi prog tbl runtime s tr s') :
    tr = [] ∧ s'.func = s.func ∧ Reads.ofState s'.m = Reads.ofState s.m ∧
      ∃ b, (Reads.ofState s.m).condition cond = some b ∧
        evalW (wArena ar') E ρ (Reads.ofState s.m) (c.val + 1) c.val = boolWord b ∧
        (if b then mf.ops.val[s'.m.pc]? = some (.Label label) else s'.m.pc = pos.val + 1) := by
  have hop := opAt_of at_ op
  have hpos := at_.pc
  have hpc : mf.ops.val[s.m.pc]? = some (.Jcc cond label) := by rw [hpos]; exact op
  have hcw : (wArena ar')[c.val]? = some (.SetCC code f f) := by
    rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, hc]
    simp [ofExtractedLeaf, decodeLeaf, ofExtracted]
  have hcc : condOfCode code.val = some cond := by
    cases cond <;> simp only [ssa_sym.sym.cond_code] at hcode <;>
      (have e := Result.ok_injective hcode; subst e; rfl)
  have hev : ∀ R : Reads, evalW (wArena ar') E ρ R (c.val + 1) c.val = optWord (R.condition cond) := by
    intro R
    simp [evalW, evalNode, hcw, hcc, isFlagsLeaf, u, hf]
  cases st with
  | localOp hr hf' hs hk =>
    rw [at_.ops] at hf'; cases hf'
    cases hs
    case jccTaken =>
      rename_i c' l' k h1 h2 h3
      rw [hpc] at h1
      simp only [Option.some.injEq, beamc_core.mach.MachOp.Jcc.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      refine ⟨rfl, rfl, rfl, true, by rw [condition_ofState]; exact h2, ?_, ?_⟩
      · rw [hev, condition_ofState, h2]; rfl
      · exact h3
    case jccNot =>
      rename_i c' l' h1 h2
      rw [hpc] at h1
      simp only [Option.some.injEq, beamc_core.mach.MachOp.Jcc.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      refine ⟨rfl, rfl, rfl, false, by rw [condition_ofState]; exact h2, ?_, ?_⟩
      · rw [hev, condition_ofState, h2]; rfl
      · show s.m.pc + 1 = pos.val + 1
        rw [hpos]
    all_goals simp_all
  | rtCall hr hc _ _ => simp [MachEv.AbiTable.calleeAt, hop] at hc
  | _ => simp_all

/-! ## T13: `CallRt BifCmp` -/

/-- **T13 `CallRt BifCmp`**: the `rtCall` edge under R-RT-BifCmp (`BifCmpResult`, W_TERM_CMP)
is the `Float` step's effect: `cret` gets the `TermCmp` node's word, the other caller-saved
registers and the flags are clobbered, the callee-saved registers, SP / `ctx` and memory kept;
`Pins` kept. -/
theorem bifCmp_effect {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs atoms} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {sp : Std.I64} {k : Std.U32}
    {start on_path first prev sub o p' ar' sp' on' first' prev' sub'}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BifCmp k) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub'))
    (ra : RegsAgree arch p.ri) {s : State W} (at_ : At prog mf s pos) {E : WEnv}
    (pins : Pins arch.spReg arch.ctxReg (spWord sp) E (Reads.ofState s.m)) {tr s'}
    (st : MachEvStep arch abi prog tbl runtime s tr s') :
    ∃ ws, o = .Step .Float ws ∧
      StepEffect (wArena ar') E (Reads.ofState s.m) (Reads.ofState s'.m) ws.val ∧
      Pins arch.spReg arch.ctxReg (spWord sp) E (Reads.ofState s'.m) ∧
      tr = [] ∧ s'.func = s.func ∧ s'.m.pc = pos.val + 1 := by
  sorry

/-! ## Barriers (T7 / T8 / T9 `Send`): the call outcome -/

/-- Runs of the machine: the trace is the concatenation of the edges'. -/
inductive Run (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (tbl : MachEv.AbiTable W)
    (runtime : Runtime W) : State W → Trace → State W → Prop where
  | refl (s) : Run arch abi prog tbl runtime s [] s
  | step {s tr s' tr' s''} : MachEvStep arch abi prog tbl runtime s tr s' →
      Run arch abi prog tbl runtime s' tr' s'' → Run arch abi prog tbl runtime s (tr ++ tr') s''

/-- **What a call does, back at the next op** (P1's rule 6/10 ruling, with (a) the caller's stack,
(b) the `ctx` frame rule, (c) the heap view): the call resumes at the next op in the same function
and frames with SP and `ctx` kept; every `ctx` word the row does not write is kept (a collecting
row may relocate the exception words and x registers); every stack word is in the row's written
slots, unchanged, or (collecting) a relocated root; a collecting call keeps only `Relocated` and the
non-root CSRs, a non-collecting one every CSR, the young generation's start and every
representation (`ReprKept`). This is `RowSat`'s frame, for any row (`rowSat_callBack`); a
compiled callee's run gives it through its contract (`CalleeOk`, T7). The outcome (returned /
raised) is the row's own (`bifDirect_result`). -/
structure CallBack (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (row : AbiRow)
    (s s' : State W) : Prop where
  pc : s'.m.pc = s.m.pc + 1
  func : s'.func = s.func
  frames : s'.frames = s.frames
  running : s'.outcome = .running
  sp : s'.m.regs arch.spReg = s.m.regs arch.spReg
  ctx : s'.m.regs arch.ctxReg = s.m.regs arch.ctxReg
  ctxw : ∀ f, CtxReal abi f → row.ctxWrites f = false → ctxWord abi s' f = ctxWord abi s f ∨
    (row.collects = true ∧ (f = .excReason ∨ f = .excTrace ∨ ∃ i, f = .xReg i))
  stack : ∀ a, InStack arch s a → a % 8 = 0 → Written row s.m a ∨
    s'.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) ∨
    (row.collects = true ∧
      Loc.slot (BitVec.ofNat 64 a) ∈ machRoots arch abi prog s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites)
  heap : if row.collects then
      Relocated arch abi prog (s.m.pc + 1) (row.liveX s.m) s s' row.ctxWrites ∧
      (∀ r ∈ arch.csrs, Loc.reg r ∉ machRoots arch abi prog s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites →
        s'.m.regs r = s.m.regs r)
    else
      (∀ r ∈ arch.csrs, s'.m.regs r = s.m.regs r) ∧ s'.proc.youngLo = s.proc.youngLo ∧
      ReprKept arch prog s s'

/-- **A runtime row that resumes at the next op is a `CallBack`.** -/
theorem rowSat_callBack {runtime : Runtime W} {sig} {row : AbiRow} {s s' : State W} {tr : Trace}
    (h : RowSat arch abi prog runtime sig row s tr s') (next : row.resumes = .next) :
    CallBack arch abi prog row s s' := by
  unfold RowSat at h
  obtain ⟨hres, hrun, -, -, -, -, -, -, -, hctx, -, hctxw, hstack, hheap, -⟩ := h
  rw [next] at hres
  obtain ⟨pc, func, frames, -, sp⟩ := hres
  refine ⟨pc, func, frames, hrun, sp, hctx, hctxw, fun a ha h8 => hstack next a ha h8, ?_⟩
  cases hc : row.collects
  · simp only [hc] at hheap ⊢
    exact ⟨hheap.1, hheap.2.1, hheap.2.2.1⟩
  · simp only [hc, if_true] at hheap ⊢
    exact hheap

/-! ### T8 `call_bif_direct` -/

/-- **The BIF row's outcome** (`RowSem.bifDirect`, R-RT-CallBifDirect): the key in argument 1 names
an F0 builtin `(m, f, n)`, the `n` arguments `arch.arg s.m (2 + i)` represent the BIF's arguments,
and the call returns a value represented in the return register, or raises (`THE_NON_VALUE` and
the exception). -/
theorem bifDirect_result {runtime : Runtime W} {sig} {row : AbiRow} {s s' : State W} {tr : Trace}
    (h : RowSat arch abi prog runtime sig row s tr s') (sem : row.sem = .bifDirect) :
    ∃ modAtom funAtom arity vals outcome w₁,
      prog.bifOfKey (arch.arg s.m 1).toNat = some (modAtom, funAtom, arity) ∧
      2 + arity ≤ arch.cArgs.length ∧
      BeamcProofs.Spec.F0Builtin (prog.atomName modAtom) (prog.atomName funAtom) arity ∧
      ArgsRepr (heapView arch prog s) ((List.range arity).map (fun i => arch.arg s.m (2 + i))) vals ∧
      runtime.bifStep s.proc.world (prog.modAtom s.func) modAtom funAtom vals = (outcome, w₁, tr) ∧
      match outcome with
      | .returned v => FullRepr (heapView arch prog s') (s'.m.regs arch.retReg) v
      | .raised e => s'.m.regs arch.retReg = theNonValue ∧ ExcOf arch abi prog s' e := by
  unfold RowSat at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hsem, -⟩ := h
  rw [sem] at hsem
  obtain ⟨m, f, n, vals, out, hk, hn, hb, hargs, hstep, hout⟩ := hsem
  exact ⟨m, f, n, vals, out, w₁, hk, hn, hb, hargs, hstep, hout⟩

/-- Along a direct BIF call's `BifArgs` (registers other than `ctx` / SP), every arena grows into
the last. -/
theorem bifArgs_grows {p : mach_verify.segprod.Prod} {s : Std.I64}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {args : List Std.U32}
    (rn : ∀ r ∈ p.ri.args.val, ¬ r = p.ri.ctx ∧ ¬ r = p.ri.sp)
    {arenas : List BeamcCore.Opt.ssa_sym.sym.Arena}
    (alast : arenas[args.length]? = some ar')
    (hall : ∀ j (hj : j < args.length), ∃ ra a b, p.ri.args.val[2 + j]? = some ra ∧ arenas[j]? = some a ∧
      arenas[j + 1]? = some b ∧ mach_verify.segprod.reg p a ra s = ok (args[j], b)) :
    ∀ d j (b : BeamcCore.Opt.ssa_sym.sym.Arena), j + d = args.length → arenas[j]? = some b →
      Grows b ar' := by
  intro d
  induction d with
  | zero =>
    intro j b hj hb
    simp at hj; subst hj
    rw [alast] at hb; cases hb; exact Grows.refl _
  | succ d ih =>
    intro j b hj hb
    obtain ⟨ra, a, c, hra, ha, hc, hreg⟩ := hall j (by omega)
    rw [hb] at ha; cases ha
    have := rn ra (List.mem_of_getElem? hra)
    exact (reg_grows hreg this.1 this.2).trans (ih (j + 1) c (by omega) hc)

theorem callClobbers_grows {p : mach_verify.segprod.Prod} {a b : BeamcCore.Opt.ssa_sym.sym.Arena}
    {rets} {ws} (h : mach_verify.segprod.call_clobbers p a rets = ok (ws, b)) : Grows a b := by
  unfold mach_verify.segprod.call_clobbers at h
  obtain ⟨⟨pl, a1⟩, hpl, h⟩ := (bind_eq_ok _ _ _).mp h
  have g1 : Grows a a1 := intern_grows (by unfold ssa_sym.sym.Arena.imm at hpl; exact hpl)
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  exact g1

theorem spNode_grows {a b : BeamcCore.Opt.ssa_sym.sym.Arena} {d : Std.I64} {x : Std.U32}
    (h : mach_verify.segprod.sp_node a d = ok (x, b)) : Grows a b := by
  unfold mach_verify.segprod.sp_node at h
  obtain ⟨⟨base, a1⟩, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  have g1 := intern_grows hb
  split at h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2]; exact g1
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨kk, a2⟩, hk, h⟩ := (bind_eq_ok _ _ _).mp h
    have A := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) h
    exact g1.trans ((intern_grows (by unfold ssa_sym.sym.Arena.imm at hk; exact hk)).trans
      ⟨A.1, A.2.1⟩)

theorem gcRoots_loop2_grows {a b : BeamcCore.Opt.ssa_sym.sym.Arena} {sp : Std.I64}
    {roots out : alloc.vec.Vec opt_verify.seg.Loc}
    {rs : alloc.vec.Vec beamc_core.abi.StackMapRoot} {i : Std.Usize}
    (h : mach_verify.segprod.gc_roots_loop2 a sp roots rs i = ok (out, b)) : Grows a b := by
  unfold mach_verify.segprod.gc_roots_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (z : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec opt_verify.seg.Loc × Std.Usize) =>
      Grows a z.1)
    (fun (y : alloc.vec.Vec opt_verify.seg.Loc × BeamcCore.Opt.ssa_sym.sym.Arena) => Grows a y.2)
    ?_ ?_ _ _ (Grows.refl a) h
  · rintro ⟨a1, r1, j1⟩ ⟨a2, r2, j2⟩ g step
    dsimp only at g ⊢
    unfold mach_verify.segprod.gc_roots_loop2.body at step
    dsimp only at step
    split at step
    · obtain ⟨r, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨a3, r3⟩, hm, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      refine g.trans ?_
      split at hm
      · obtain ⟨_, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
        obtain ⟨_, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
        have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        rw [← e.1]; exact Grows.refl _
      · obtain ⟨_, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
        obtain ⟨_, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
        obtain ⟨⟨ad, a4⟩, hsp, hm⟩ := (bind_eq_ok _ _ _).mp hm
        obtain ⟨_, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
        have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        rw [← e.1]; exact spNode_grows hsp
      · have e := Result.ok_injective hm
        simp only [Prod.mk.injEq] at e
        rw [← e.1]; exact Grows.refl _
    · cases Result.ok_injective step
  · rintro ⟨a1, r1, j1⟩ ⟨o1, b1⟩ g step
    dsimp only at g ⊢
    unfold mach_verify.segprod.gc_roots_loop2.body at step
    dsimp only at step
    split at step
    · obtain ⟨r, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨a3, r3⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact g

theorem gcRoots_grows {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {a b : BeamcCore.Opt.ssa_sym.sym.Arena} {k : Std.U32} {s : Std.I64}
    {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.gc_roots p mf a k s = ok (roots, b)) : Grows a b := by
  unfold mach_verify.segprod.gc_roots at h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    rw [← e.2]; exact Grows.refl _
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    dsimp only at h
    split at h
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      rw [← e.2]; exact Grows.refl _
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      exact gcRoots_loop2_grows h

theorem callRoots_grows {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {a b : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {s : Std.I64}
    {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.call_roots p mf a pos s = ok (roots, b)) : Grows a b := by
  obtain ⟨k, -, ⟨-, -, rfl⟩ | ⟨-, hg⟩⟩ := BeamcProofs.RouteB.E2.call_roots_spec h
  · exact Grows.refl _
  · exact gcRoots_grows hg

/-- **T8 `call_bif_direct`, the arguments**: the barrier `Barrier B_CALL_BIF [m, f] args`, argument
`j`'s node evaluating at the reads before the op to the BIF row's argument word `arch.arg s.m
(2 + j)` (argument register `2 + j`). -/
theorem callBifDirect_args {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs atoms} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {sp : Std.I64}
    {func k : Std.U32} (hf : mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok func)
    {start on_path first prev sub o p' ar' sp' on' first' prev' sub'}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc func k) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub'))
    (ra : RegsAgree arch p.ri) (rn : ∀ r ∈ p.ri.args.val, ¬ r = p.ri.ctx ∧ ¬ r = p.ri.sp)
    (noOvf : ar'.overflow = false) {E : WEnv} {ρ : Nat → BitVec 64} (m : BeamcProofs.Sim.MState) :
    ∃ imm args roots ws, o = .Step (.Barrier mach_verify.segprod.B_CALL_BIF imm args roots) ws ∧
      ∀ j (hj : j < args.val.length),
        evalW (wArena ar') E ρ (Reads.ofState m) (args.val[j].val + 1) args.val[j].val =
          arch.arg m (2 + j) := by
  obtain ⟨-, -, hc⟩ := BeamcProofs.RouteB.E2.one_op_callBifDirect hf h
  obtain ⟨a1, kk, -, -, mm, ff, n, -, guard, args, ar1, hlen, ⟨arenas, alen, a0, alast, hall⟩,
    ws, imm, ar2, roots, hws, hroots, -, ho⟩ := BeamcProofs.RouteB.E2.call_bif_direct_ok hc
  refine ⟨imm, args, roots, ws, ho, fun j hj => ?_⟩
  obtain ⟨r, a, b, hr, ha, hb, hreg⟩ := hall j hj
  have g1 : Grows ar1 ar' := (callClobbers_grows hws).trans (callRoots_grows hroots)
  have gb : Grows b ar' :=
    (bifArgs_grows rn alast hall (args.val.length - (j + 1)) (j + 1) b (by omega) hb).trans g1
  have bo : b.overflow = false := by
    cases e : b.overflow
    · rfl
    · rw [gb.2 e] at noOvf; cases noOvf
  have := rn r (List.mem_of_getElem? hr)
  rw [reg_eval hreg this.1 this.2 gb.1 bo (Reads.ofState m)]
  have hc : arch.cArgs[2 + j]? = some r.val := by
    rw [← ra.args, List.getElem?_map, hr]; rfl
  simp [Arch.arg, hc, Reads.ofState]

/-! ### T8 `ApplyMfaPacked` + `CallInd`: the x-register arguments -/

/-- Word `j` of `xreg_words`: `ctx` x register `j` (`xreg_word j`), the arena threaded from
`arenas[j]` to `arenas[j+1]`. -/
def XWords (ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena) (ws : List Std.U32) : Prop :=
  ∃ arenas : List BeamcCore.Opt.ssa_sym.sym.Arena, arenas.length = ws.length + 1 ∧
    arenas[0]? = some ar ∧ arenas[ws.length]? = some ar' ∧
    ∀ j (hj : j < ws.length), ∃ a b, ∃ k : Std.Usize, k.val = j ∧ arenas[j]? = some a ∧
      arenas[j + 1]? = some b ∧ mach_verify.segprod.xreg_word a k = ok (ws[j], b)

theorem xreg_words_loop_ok {n : Std.U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ws : alloc.vec.Vec Std.U32}
    (h : mach_verify.segprod.xreg_words_loop ar n (alloc.vec.Vec.new Std.U32) 0#usize = ok (ar', ws)) :
    ws.val.length = n.val ∧ XWords ar ar' ws.val := by
  unfold mach_verify.segprod.xreg_words_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (z : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32 × Std.Usize) =>
      z.2.1.val.length = z.2.2.val ∧ z.2.2.val ≤ n.val ∧ XWords ar z.1 z.2.1.val)
    (fun (y : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32) =>
      y.2.val.length = n.val ∧ XWords ar y.1 y.2.val) ?_ ?_ _ _ ?_ h
  · rintro ⟨a1, ws1, j1⟩ ⟨a2, ws2, j2⟩ ⟨hlen, hle, arenas, alen, a0, alast, hall⟩ step
    dsimp only at hlen hle alen a0 alast hall ⊢
    unfold mach_verify.segprod.xreg_words_loop.body at step
    obtain ⟨i8, hi8, step⟩ := (bind_eq_ok _ _ _).mp step
    have e8 : UScalar.cast .Usize n = i8 := by
      first | exact Result.ok_injective hi8 | (simp only [lift] at hi8; exact Result.ok_injective hi8)
    have v8 : i8.val = n.val := by rw [← e8]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    split at step
    · rename_i hlt
      have jl : j1.val < n.val := by
        have : j1.val < i8.val := by first | exact hlt | exact UScalar.lt_equiv.mp hlt | simpa using hlt
        omega
      obtain ⟨⟨x, a3⟩, hx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨ws3, hws3, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j3, hj3, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have v3 := BeamcProofs.RouteB.E2.add1_val hj3
      have av := BeamcProofs.RouteB.E2.vec_push_val hws3
      refine ⟨by rw [av, v3]; simp [hlen], by omega, arenas ++ [a3], ?_, ?_, ?_, ?_⟩
      · rw [av]; simp [alen]
      · rw [List.getElem?_append_left (by omega)]; exact a0
      · rw [av, List.getElem?_append_right (by simp; omega)]; simp [alen]
      · intro j hj
        rw [av] at hj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases ej : j = ws1.val.length
        · subst ej
          refine ⟨a1, a3, j1, hlen.symm, ?_, ?_, ?_⟩
          · rw [List.getElem?_append_left (by omega)]; exact alast
          · rw [List.getElem?_append_right (by omega)]; simp [alen]
          · simp only [av, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem_singleton]
            exact hx
        · have hj' : j < ws1.val.length := by omega
          obtain ⟨a, b, k, hk, ha, hb, hr⟩ := hall j hj'
          refine ⟨a, b, k, hk, ?_, ?_, ?_⟩
          · rw [List.getElem?_append_left (by omega)]; exact ha
          · rw [List.getElem?_append_left (by omega)]; exact hb
          · simp only [av, List.getElem_append_left hj']
            exact hr
    · have e := Result.ok_injective step
      cases e
  · rintro ⟨a1, ws1, j1⟩ ⟨a2, ws2⟩ ⟨hlen, hle, hws⟩ step
    dsimp only at hlen hle hws ⊢
    unfold mach_verify.segprod.xreg_words_loop.body at step
    obtain ⟨i8, hi8, step⟩ := (bind_eq_ok _ _ _).mp step
    have e8 : UScalar.cast .Usize n = i8 := by
      first | exact Result.ok_injective hi8 | (simp only [lift] at hi8; exact Result.ok_injective hi8)
    have v8 : i8.val = n.val := by rw [← e8]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have : n.val ≤ j1.val := by
        have : ¬ j1.val < i8.val := by first | exact hge | simpa using hge
        omega
      exact ⟨by omega, hws⟩
  · exact ⟨rfl, by simp, [ar], rfl, rfl, rfl, fun j hj => by simp at hj⟩

/-- **`xreg_words n`** (`n ≤ 16`): word `j` is the 8-byte `InMem` leaf at `ctx + 0x68 + 8 j`
(`ctx` x register `j`), its address's word `E.ctx + 0x68 + 8 j` under any coherent ρ of a later
arena without overflow. -/
theorem xreg_words_eval {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {n : Std.U32}
    {args : alloc.vec.Vec Std.U32} (h : mach_verify.segprod.xreg_words ar n = ok (.Ok args, ar1))
    {T : BeamcCore.Opt.ssa_sym.sym.Arena} (g : Grows ar1 T) (To : T.overflow = false)
    {E : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena T) E ρ)
    (small : T.nodes.val.length ≤ 4294967295) :
    args.val.length = n.val ∧ ∀ j (hj : j < args.val.length), ∃ ad : Std.U32,
      (wArena T)[args.val[j].val]? = some (.InMem ad 8#u8) ∧
      ρ ad.val = E.ctx + BitVec.ofNat 64 (104 + 8 * j) := by
  unfold mach_verify.segprod.xreg_words at h
  obtain ⟨i0, hi0, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  rename_i hle
  obtain ⟨⟨a1, out⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
  obtain ⟨rfl, har⟩ := e
  subst a1
  obtain ⟨hlen, arenas, alen, a0, alast, hall⟩ := xreg_words_loop_ok hl
  have n16 : n.val ≤ 16 := by
    have e0 : UScalar.cast .Usize n = i0 := by
      first | exact Result.ok_injective hi0 | (simp only [lift] at hi0; exact Result.ok_injective hi0)
    have v0 : i0.val = n.val := by rw [← e0]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have : ¬ i0.val > 16 := by first | (simpa [abi.CTX_X_REG_COUNT] using hle) | exact hle
    omega
  refine ⟨hlen, fun j hj => ?_⟩
  -- every arena after word `j` grows into the last
  have chain : ∀ d i (b : BeamcCore.Opt.ssa_sym.sym.Arena), i + d = out.val.length →
      arenas[i]? = some b → Grows b ar1 := by
    intro d
    induction d with
    | zero =>
      intro i b hi hb
      simp at hi; subst hi
      rw [alast] at hb; cases hb; exact Grows.refl _
    | succ d ih =>
      intro i b hi hb
      obtain ⟨a, c, _, -, ha, hc, hx⟩ := hall i (by omega)
      rw [hb] at ha; cases ha
      exact (xreg_grows hx).trans (ih (i + 1) c (by omega) hc)
  obtain ⟨a, b, k, hk, -, hb, hx⟩ := hall j hj
  have gb : Grows b T := (chain (out.val.length - (j + 1)) (j + 1) b (by omega) hb).trans g
  have bo : b.overflow = false := by
    cases e : b.overflow
    · rfl
    · rw [gb.2 e] at To; cases To
  obtain ⟨ad, had, hρ⟩ := xreg_eval hx (by omega) gb.1 bo pv small
  exact ⟨ad, had, by rw [hρ, hk]⟩

/-- **T8 `CallInd` after a resolved `ApplyMfaPacked`**: the barrier `Barrier B_CALL_BIF [m, f] args`,
`args` the first `n` `ctx` x registers (`n` from the packed MFA), word `j` the `InMem` leaf at
`ctx + 0x68 + 8 j` (the `applyMfa` row's `ctxWord abi s (.xReg j)`). -/
theorem callInd_args {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs atoms} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {sp : Std.I64}
    {a : Std.U8} {b : Std.U32}
    {start on_path first prev sub o p' ar' sp' on' first' prev' sub'}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallInd a b) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub'))
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295)
    {E : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar') E ρ) :
    ∃ m f n imm args roots ws, p.resolved = some (m, f, n) ∧
      o = .Step (.Barrier mach_verify.segprod.B_CALL_BIF imm args roots) ws ∧ args.val.length = n.val ∧
      ∀ j (hj : j < args.val.length), ∃ ad : Std.U32,
        (wArena ar')[args.val[j].val]? = some (.InMem ad 8#u8) ∧
        ρ ad.val = E.ctx + BitVec.ofNat 64 (104 + 8 * j) := by
  obtain ⟨-, -, m, f, n, hres, args, ar1, hx, r0, -, ws, imm, ar2, roots, hws, hroots, -, ho⟩ :=
    BeamcProofs.RouteB.E2.one_op_callInd h
  obtain ⟨hlen, hj⟩ :=
    xreg_words_eval hx ((callClobbers_grows hws).trans (callRoots_grows hroots)) noOvf pv small
  exact ⟨m, f, n, imm, args, roots, ws, hres, ho, hlen, hj⟩

/-! ### T7 `CallFunc f`: the callee's contract -/

/-- The first return of a run to the op after `s`'s, in `s`'s function and frames. -/
def BackAt (s s' : State W) : Prop :=
  s'.func = s.func ∧ s'.frames = s.frames ∧ s'.m.pc = s.m.pc + 1

/-- **The callee's contract** (P1 12-14 14:40, discharged at composition by the function-level
induction, LV's `CutPremises`): from the state after the call edge, every run whose first return
reaches the op after the call is a `CallBack` as a collecting row (`row` names the frame the callee
keeps: no `ctx` writes, no written slots, its roots relocated), with a returned or raised outcome. -/
def CalleeOk (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (tbl : MachEv.AbiTable W)
    (runtime : Runtime W) (row : AbiRow) (s : State W) : Prop :=
  ∀ (tr : Trace) s₁ s', MachEvStep arch abi prog tbl runtime s [] s₁ →
    Run arch abi prog tbl runtime s₁ tr s' → BackAt s s' →
    (∀ (tr₁ : Trace) s₂ (tr₂ : Trace), tr = tr₁ ++ tr₂ → Run arch abi prog tbl runtime s₁ tr₁ s₂ →
      BackAt s s₂ → s₂ = s') →
    CallBack arch abi prog row s s' ∧
    ((s'.m.regs arch.retReg ≠ theNonValue ∧
        ∃ v, FullRepr (heapView arch prog s') (s'.m.regs arch.retReg) v) ∨
      (s'.m.regs arch.retReg = theNonValue ∧ ∃ e, ExcOf arch abi prog s' e))

/-- **T7 `CallFunc f`** (a compiled function): the segment's `Barrier B_CALL_DIRECT [f] args` step,
the callee's arguments the barrier's `args` words (`tailJmpFunc_words`' shape: an argument
register's `InReg` leaf, past them the `ctx` x register's `InMem` leaf), and, given the callee's
contract, every run back to the next op a `CallBack` with a returned / raised outcome. -/
theorem callFunc_back {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs atoms} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {sp : Std.I64}
    {func k : Std.U32} (direct : func.val < 4294967040)
    {start on_path first prev sub o p' ar' sp' on' first' prev' sub'}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc func k) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub'))
    {row : AbiRow} {s : State W} (callee : CalleeOk arch abi prog tbl runtime row s)
    {tr : Trace} {s₁ s' : State W} (e1 : MachEvStep arch abi prog tbl runtime s [] s₁)
    (run : Run arch abi prog tbl runtime s₁ tr s') (back : BackAt s s')
    (first : ∀ (tr₁ : Trace) s₂ (tr₂ : Trace), tr = tr₁ ++ tr₂ →
      Run arch abi prog tbl runtime s₁ tr₁ s₂ → BackAt s s₂ → s₂ = s') :
    (∃ imm args roots ws, o = .Step (.Barrier mach_verify.segprod.B_CALL_DIRECT imm args roots) ws) ∧
      CallBack arch abi prog row s s' ∧
      ((s'.m.regs arch.retReg ≠ theNonValue ∧
          ∃ v, FullRepr (heapView arch prog s') (s'.m.regs arch.retReg) v) ∨
        (s'.m.regs arch.retReg = theNonValue ∧ ∃ e, ExcOf arch abi prog s' e)) := by
  obtain ⟨-, -, np, nr, -, args, ar1, -, rets, -, ws, imm, ar2, roots, -, -, -, ho⟩ :=
    BeamcProofs.RouteB.E2.one_op_callFunc direct h
  exact ⟨⟨imm, args, roots, ws, ho⟩, callee tr s₁ s' e1 run back first⟩

end BeamcProofs.RouteB.E2.Glue

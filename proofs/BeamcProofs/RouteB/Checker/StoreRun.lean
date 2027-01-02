import BeamcProofs.CertCheck.SegprodErr
import BeamcProofs.CertCheck.SegprodLand
import BeamcProofs.RouteB.Checker.HeapMovesRun
import BeamcProofs.RouteB.Checker.ResolverKey
import BeamcProofs.RouteB.Checker.WalkStore

/-!
# What the next step of a followed run writes (`RunsOwe.writes`, CUT-P-GUARD, MACRO-FACTS; LV)

`RunGuard.stepWritesKeep_of_store` asks one thing of the walk: where a `Store` not through SP goes. A run followed up to
`n` answers it at every position up to `n` (`HeapMovesRun.here_followed`):

* where the walk's invariant holds, the word is a `StoreZone` word of the walk's environment (`WalkStore`), whose entry
  SP is at or below the machine's entry slot: the producer's offset is `0`, or it is the frame's in an entered
  activation, and there the frame is up (`Up`);
* a resolver's window and propagation code have no `Store`.

`Up` is a fact of the machine's run: in an entered activation the frame is up, or the pc is past a `FrameExit`, from
where the code goes only to the activation's end (`AfterExit`). `up_step` keeps it at every edge; at a `FrameExit` the
walk says what follows (`afterExit_run`).

`runHere` (a followed run) and `hereAll` (`SoFar`) carry the frames (`FrInv`), the stack limit (`ProbeInv`) and `Up`
along the run, `ind_run` the answer inside a resolver's call (`IndInv`), and `writes_owed`
is `RunsOwe.writes`. Named premises: `stub`, a `Store` inside a cold stub (T6, G7); of the program, `CodeStatic`
(CUT-STRUCT-UNCHECKED, V1b), `MoveStat`, `Keys` and `frame`, the linked frame size (`Top.LinkedX86.frame`).
-/

namespace BeamcProofs.CertCheck.SegprodTrace

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

set_option maxHeartbeats 1000000 in
/-- A refused `FrameExit` has a nonzero code. -/
theorem one_op_nz_FrameExit {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {f : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameExit f) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : ErrNZ r := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  nz_auto

end BeamcProofs.CertCheck.SegprodTrace

namespace BeamcProofs.RouteB.Checker.StoreRun

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts SegWF)
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.CutUnwind (RunCode IsWin)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.HeapMovesRun
open BeamcProofs.RouteB.Checker.HeapRun (HeapHere)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.ResolverKey (Keys)
open BeamcProofs.RouteB.Checker.RunFrames
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic StoreFacts)
open BeamcProofs.RouteB.Checker.RunPos (OnProp)
open BeamcProofs.RouteB.Checker.RunProbe
open BeamcProofs.RouteB.Checker.WalkPos
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-! ## Past a `FrameExit` -/

theorem opAt_of {prog : MachEv.Prog} {g k : Nat} {ops : List beamc_core.mach.MachOp}
    (hf : prog.funcs[g]? = some ops) : prog.opAt g k = ops[k]? := by
  simp only [MachEv.Prog.opAt, hf, Option.bind_eq_bind, Option.bind_some]

/-- A local step is at no op that ends the activation. -/
theorem machStep_not_end {ops : List beamc_core.mach.MachOp} {m m' : MState} (h : MachStep ops m m')
    {op : beamc_core.mach.MachOp} (hop : ops[m.pc]? = some op) : ¬ EndOp op := by
  intro he
  cases op <;> first
    | exact False.elim he
    | (cases h <;> simp_all)

/-- A `Jmp`'s step goes to its label. -/
theorem machStep_jmp {ops : List beamc_core.mach.MachOp} {m m' : MState} (h : MachStep ops m m') {l : U32}
    (hop : ops[m.pc]? = some (.Jmp l)) : ∃ k, LabelAt ops l k ∧ m'.pc = k := by
  cases h with
  | jmp h hl =>
    rw [hop] at h
    cases h
    exact ⟨_, hl, rfl⟩
  | _ => all_goals (exfalso; simp_all)

/-- **Past the activation's `FrameExit`**: at the op that ends it, or in a propagation code after an op that is no
compare, move or reload, from where the code goes on over labels, jumps and the non-value's load to its `Ret`. -/
def AfterExit (P : WProg World) (s : MachEv.State World) : Prop :=
  (∃ op, P.prog.opAt s.func s.m.pc = some op ∧ EndOp op) ∨
  ∃ ops pcs i, ∃ (hi : i + 1 < pcs.length), P.prog.funcs[s.func]? = some ops ∧
    RunCode P.arch P.prog s.func ops pcs ∧ (∀ op, ops[pcs[i]]? = some op → ¬ IsWin op) ∧ s.m.pc = pcs[i + 1]

/-- The ops past a `FrameExit`. -/
theorem afterExit_op {P : WProg World} {s : MachEv.State World} (h : AfterExit P s) :
    ∃ op, P.prog.opAt s.func s.m.pc = some op ∧
      (EndOp op ∨ (∃ l, op = .Label l) ∨ (∃ l, op = .Jmp l) ∨ (∃ d v, op = .MovRI d v) ∨ ∃ f, op = .FrameExit f) := by
  rcases h with ⟨op, ho, he⟩ | ⟨ops, pcs, i, hi, hf, code, hn, hp⟩
  · exact ⟨op, ho, .inl he⟩
  obtain ⟨-, hsteps, ⟨last, hl, hret⟩, hjcc, -⟩ := id code
  have n1 := code.next_std hi hn
  have at_ : ∀ o, ops[pcs[i + 1]]? = some o → P.prog.opAt s.func s.m.pc = some o := by
    intro o h
    rw [opAt_of hf, hp]
    exact h
  rcases Nat.lt_or_ge (i + 1 + 1) pcs.length with h | h
  · have hs := (hsteps (i + 1) h).std n1
    generalize pcs[i + 1 + 1] = q at hs
    cases hs with
    | cmp h1 _ _ => exact (n1 _ h1 trivial).elim
    | jcc h1 _ _ =>
      obtain ⟨a, v, h2⟩ := hjcc i hi _ h1
      exact (hn _ h2 trivial).elim
    | label h1 => exact ⟨_, at_ _ h1, .inr (.inl ⟨_, rfl⟩)⟩
    | jmp h1 _ _ => exact ⟨_, at_ _ h1, .inr (.inr (.inl ⟨_, rfl⟩))⟩
    | movNV h1 _ _ => exact ⟨_, at_ _ h1, .inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))⟩
    | frameExit h1 _ _ => exact ⟨_, at_ _ h1, .inr (.inr (.inr (.inr ⟨_, rfl⟩)))⟩
  · have e : pcs[i + 1] = last := by
      rw [List.getLast?_eq_getElem?, show pcs.length - 1 = i + 1 by omega, List.getElem?_eq_getElem hi] at hl
      exact Option.some.inj hl
    exact ⟨.Ret, at_ .Ret (by rw [e]; exact hret), .inl trivial⟩

/-- **A local step past the `FrameExit` stays past it.** -/
theorem afterExit_local {P : WProg World} {s : MachEv.State World} (h : AfterExit P s)
    {ops : List beamc_core.mach.MachOp} (hops : P.prog.funcs[s.func]? = some ops) {m' : MState}
    (step : MachStep ops s.m m') : AfterExit P { s with m := m' } := by
  rcases h with ⟨op, ho, he⟩ | ⟨ops', pcs, i, hi, hf, code, hn, hp⟩
  · rw [opAt_of hops] at ho
    exact absurd he (machStep_not_end step ho)
  obtain rfl : ops = ops' := Option.some.inj (hops.symm.trans hf)
  obtain ⟨-, hsteps, ⟨last, hl, hret⟩, hjcc, -⟩ := id code
  have n1 := code.next_std hi hn
  rcases Nat.lt_or_ge (i + 1 + 1) pcs.length with h | h
  · refine .inr ⟨ops, pcs, i + 1, h, hf, code, n1, ?_⟩
    show m'.pc = pcs[i + 1 + 1]
    have next : (∀ l, ops[s.m.pc]? ≠ some (.Jmp l)) → (∀ c l, ops[s.m.pc]? ≠ some (.Jcc c l)) →
        m'.pc = s.m.pc + 1 := by
      intro h1 h2
      rcases step.pc_cases with e | ⟨l, k, h3 | ⟨c, h3⟩, -⟩
      · exact e
      · exact absurd h3 (h1 l)
      · exact absurd h3 (h2 c l)
    have fr := step.not_frame
    have jmp := fun l => machStep_jmp step (l := l)
    rw [hp] at next fr jmp
    have hs := (hsteps (i + 1) h).std n1
    generalize pcs[i + 1 + 1] = q at hs ⊢
    cases hs with
    | cmp h1 _ _ => exact (n1 _ h1 trivial).elim
    | jcc h1 _ _ =>
      obtain ⟨a, v, h2⟩ := hjcc i hi _ h1
      exact (hn _ h2 trivial).elim
    | label h1 => exact next (fun l h => by rw [h1] at h; cases h) (fun c l h => by rw [h1] at h; cases h)
    | jmp h1 _ hu =>
      obtain ⟨k, h2, e⟩ := jmp _ h1
      rw [e]
      exact hu k h2
    | movNV h1 _ _ => exact next (fun l h => by rw [h1] at h; cases h) (fun c l h => by rw [h1] at h; cases h)
    | frameExit h1 _ _ => exact absurd h1 (fr _).2
  · exfalso
    have e : pcs[i + 1] = last := by
      rw [List.getLast?_eq_getElem?, show pcs.length - 1 = i + 1 by omega, List.getElem?_eq_getElem hi] at hl
      exact Option.some.inj hl
    exact machStep_not_end step (op := .Ret) (by rw [hp, e]; exact hret) trivial

/-! ## The frame of an entered activation -/

/-- **In an entered activation the frame is up**, or the pc is past its `FrameExit`. -/
def Up (P : WProg World) (dep : Nat → Nat → Bool) (s : MachEv.State World) : Prop :=
  s.entered = true → dep s.func s.m.pc = true ∨ AfterExit P s

/-- **Every edge keeps `Up`** (x86-64). `exit`: what follows the `FrameExit` the step is at. -/
theorem up_step {P : WProg World} {dep : Nat → Nat → Bool} {abi : MachEv.Abi} {runtime : Runtime World}
    {s s' : MachEv.State World} {tr : Trace} (st : RunStatic P.prog P.tbl dep) (I : FrInv abi P.prog P.tbl dep s)
    (U : Up P dep s)
    (exit : ∀ f, P.prog.opAt s.func s.m.pc = some (.FrameExit f) → ∀ t : MachEv.State World, t.func = s.func →
      t.m.pc = s.m.pc + 1 → AfterExit P t)
    (h : MachEvStep MachEv.Arch.x86 abi P.prog P.tbl runtime s tr s') : Up P dep s' := by
  cases h with
  | localOp _ hops hstep _ =>
    intro en
    rcases U en with hd | ha
    · refine .inl ?_
      show dep s.func (MState.pc _) = true
      rw [st.depth.step hops hstep]
      exact hd
    · exact .inr (afterExit_local ha hops hstep)
  | rtCall _ hc _ sat =>
    rename_i c _ _
    unfold MachEv.RowSat at sat
    obtain ⟨res, -⟩ := sat
    cases hr : (P.tbl.row c).resumes with
    | next =>
      rw [hr] at res
      obtain ⟨pc, fn, -, en, -⟩ := res
      intro e
      rw [en] at e
      rcases U e with hd | ha
      · refine .inl ?_
        rw [fn, pc, dep_callee st hc]
        exact hd
      · exfalso
        obtain ⟨op, ho, h⟩ := afterExit_op ha
        unfold MachEv.AbiTable.calleeAt at hc
        rw [ho] at hc
        rcases h with h | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
        · cases op <;> first
            | exact False.elim h
            | cases hc
        all_goals cases hc
    | poll =>
      rw [hr] at res
      obtain ⟨hpos, fn, -, en, -, -⟩ := res
      intro e
      rw [en] at e
      rcases U e with hd | ha
      · refine .inl ?_
        rcases hpos with pc | pc
        · rw [fn, pc, dep_callee st hc]; exact hd
        · rw [fn, pc]; exact hd
      · exfalso
        obtain ⟨op, ho, h⟩ := afterExit_op ha
        unfold MachEv.AbiTable.calleeAt at hc
        rw [ho] at hc
        rcases h with h | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
        · cases op <;> first
            | exact False.elim h
            | cases hc
        all_goals cases hc
    | restart =>
      rw [hr] at res
      obtain ⟨-, -, en, -⟩ := res
      intro e
      rw [en] at e
      cases e
  | callFunc => exact fun e => absurd (show false = true from e) Bool.false_ne_true
  | callInd => exact fun e => absurd (show false = true from e) Bool.false_ne_true
  | ret _ hop hfr _ _ post =>
    obtain ⟨-, -, -, pc, -⟩ := post
    refine fun _ => .inl ?_
    show dep _ (MState.pc _) = true
    rw [pc]
    exact (I.calls _ (by rw [hfr]; exact List.mem_cons_self ..)).1
  | retTop => exact U
  | tailFunc => exact fun e => absurd (show false = true from e) Bool.false_ne_true
  | tailInd => exact fun e => absurd (show false = true from e) Bool.false_ne_true
  | xret _ hop _ hfr _ _ post =>
    obtain ⟨-, -, -, pc, -⟩ := post
    refine fun _ => .inl ?_
    show dep _ (MState.pc _) = true
    rw [pc]
    exact (I.calls _ (by rw [hfr]; exact List.mem_cons_self ..)).1
  | xretTop => exact U
  | callXret _ hop _ _ _ _ post =>
    obtain ⟨-, -, -, pc, -⟩ := post
    refine fun _ => .inl ?_
    show dep s.func (MState.pc _) = true
    rw [pc, st.depth.next _ _ _ hop (by unfold BeamcProofs.Top.DepthKeeping; simp)]
    exact st.depth.callInd _ _ _ _ hop
  | frameNop _ hop h0 =>
    exfalso
    have e := st.frameOp _ _ _ hop
    rcases hop with hop | hop
    · exact st.up _ _ (st.depth.enter _ _ _ hop).2 (by omega)
    · exact st.up _ _ (st.depth.exit _ _ _ hop).1 (by omega)
  | frameEnter _ hop _ _ post =>
    obtain ⟨-, -, -, -, -, pc, -⟩ := post
    refine fun _ => .inl ?_
    show dep s.func (MState.pc _) = true
    rw [pc]
    exact (st.depth.enter _ _ _ hop).2
  | frameExit _ hop _ post =>
    obtain ⟨-, -, -, -, -, pc, -⟩ := post
    exact fun _ => .inr (exit _ hop _ rfl pc)
  | trap => exact U
  | jumpTable _ hop hdense =>
    rw [noDense st hop] at hdense
    cases hdense

/-! ## What follows a `FrameExit` of a followed run -/

section Exit
variable {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- **No `FrameExit` inside a resolver's call**: a tail call's is past its window. -/
theorem window_not_exit (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {j : Nat} (hin : InLen τ.len j)
    (hw : InWindow P τ.st j) (f : U32) : P.prog.opAt (τ.st j).func (τ.st j).m.pc ≠ some (.FrameExit f) := by
  intro ho
  obtain ⟨i, hij, hj4, hr, ht⟩ := hw
  obtain ⟨-, hf, hp, op, ho', h⟩ := resolver_at hP hin hr hij hj4
  have eop : op = .FrameExit f := Option.some.inj (ho'.symm.trans ho)
  subst eop
  have h3 : j = i + 3 := by
    rcases h with ⟨-, _, _, e⟩ | ⟨-, _, e⟩ | ⟨h, -⟩
    · cases e
    · cases e
    · exact h
  obtain ⟨⟨hcal, q, hq, hsh⟩, -⟩ := hr
  rcases hsh with hsh | hsh
  · obtain ⟨l, n, -, -, h4⟩ : ∃ l n,
        (P.W (τ.st i).func).mf.ops.val[q.val + 1]? = some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) ∧
        (P.W (τ.st i).func).mf.ops.val[q.val + 2]? = some (.Jcc .Eq l) ∧
        (P.W (τ.st i).func).mf.ops.val[q.val + 3]? = some (.CallInd (P.W (τ.st i).func).p0.ri.cret n) := by
      rcases hsh with hsh | hsh
      · exact resolver_ops hsh
      · exact MacroWindow.resolver_handler_ops hsh
    rw [hf, hp, hq] at ho
    cases hfun : P.prog.funcs[(τ.st i).func]? with
    | none => simp [MachEv.Prog.opAt, hfun] at ho
    | some ops =>
      rw [opAt_of hfun, hP.ops _ _ hfun, show q.val + (j - i) = q.val + 3 by omega, h4] at ho
      cases ho
  · have := ht ⟨q, hq, hsh⟩
    omega

/-- **At the walk's position a `FrameExit` is followed by the op that ends the activation** (`ends_after_exit`, or a tail
resolver's own four ops). -/
theorem afterExit_body {g : Nat} (F : FnFacts P g) (T : TableOf P g) {s : MachEv.State World} (h : AtBody P g s)
    {f : U32} (hop : P.prog.opAt s.func s.m.pc = some (.FrameExit f)) {t : MachEv.State World}
    (fn : t.func = s.func) (pc : t.m.pc = s.m.pc + 1) : AfterExit P t := by
  obtain ⟨-, _, pin, _, _, _, _, _, pi, ci, ar0, w0, y, psT, lits, tr, i, hb, -⟩ := h
  obtain ⟨_, _, _, -, -, -, -, -, -, tp⟩ := hb
  have hf : s.func = g := tp.1.trans F.func
  have hfn : P.prog.funcs[s.func]? = some (P.W g).mf.ops.val := by rw [hf]; exact F.code
  have hop' : (P.W g).mf.ops.val[s.m.pc]? = some (.FrameExit f) := by rw [← opAt_of hfn]; exact hop
  have fin : ∀ op, (P.W g).mf.ops.val[s.m.pc + 1]? = some op → EndOp op → AfterExit P t :=
    fun op h1 h2 => .inl ⟨op, by rw [fn, pc, opAt_of hfn]; exact h1, h2⟩
  obtain ⟨-, hs, _, _, -, I, -⟩ := id tp
  rcases MidState.tgtPc_head' tp with ⟨c1, hc, hp⟩ | ⟨ca, q, hp, hr, -⟩ | ⟨c1, d, hc, tl⟩ | ⟨c1, d, hc, ed⟩
  · have co : c1.op = .FrameExit f := by
      have e := c1.atOp
      rw [hp, hop'] at e
      exact (Option.some.inj e).symm
    obtain ⟨o, ho⟩ : ∃ o, c1.r = .Ok o := by
      cases hr : c1.r with
      | Ok o => exact ⟨o, rfl⟩
      | Err e =>
        exfalso
        have h1 := c1.eq
        rw [co] at h1
        exact one_op_nz_FrameExit h1 e hr (T.noErr ci hs _ _ e hc hr)
    obtain ⟨op, h1, h2⟩ := BeamcProofs.CertCheck.SegprodLand.frameExit_endOp c1 ho co
    rw [hp] at h1
    exact fin op h1 h2
  · exfalso
    have co : ca.op = .FrameExit f := by
      have e := ca.atOp
      rw [hp, hop'] at e
      exact (Option.some.inj e).symm
    rcases goto_op ca hr with ⟨l, h⟩ | ⟨l, h⟩ | ⟨_, l, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
      (rw [co] at h; cases h)
  · obtain ⟨⟨-, -, _, n, -, -, h3, h4⟩, ⟨-, hp, -⟩ | ⟨-, hp, -⟩⟩ := tl
    · exact fin (.TailJmpInd c1.pB.ri.cret) (by rw [hp]; exact h4) trivial
    · rw [hp, h4] at hop'
      cases hop'
  · exfalso
    obtain ⟨-, -, cond, l, l', -, -, hpc⟩ := ed
    rcases (I.ok _ _ hc).pb.1.labOk l' with h | ⟨l2, h⟩
    · have lt := (List.getElem?_eq_some_iff.mp hop').1
      have le : (P.W g).mf.ops.val.length ≤ Usize.max := (P.W g).mf.ops.property
      rw [hpc, h, HeapStepRun.nopos_val] at lt
      omega
    · rw [← hpc, hop'] at h
      cases h

/-- **In a propagation code** the position after a `FrameExit` is past it. -/
theorem afterExit_prop {s : MachEv.State World} (h : OnProp P s) {f : U32}
    (hop : P.prog.opAt s.func s.m.pc = some (.FrameExit f)) {t : MachEv.State World} (fn : t.func = s.func)
    (pc : t.m.pc = s.m.pc + 1) : AfterExit P t := by
  obtain ⟨ops, pcs, j, hj, hf, code, hp⟩ := h
  obtain ⟨-, hsteps, ⟨last, hl, hret⟩, -⟩ := id code
  rw [opAt_of hf, hp] at hop
  rcases Nat.lt_or_ge (j + 1) pcs.length with h | h
  · refine .inr ⟨ops, pcs, j, h, by rw [fn]; exact hf, by rw [fn]; exact code,
      fun op e hw => (by rw [hop] at e; cases e; exact hw), ?_⟩
    rw [pc, hp]
    have hs := (hsteps j h).std fun op e hw => (by rw [hop] at e; cases e; exact hw)
    generalize pcs[j + 1] = q at hs ⊢
    cases hs with
    | cmp h1 _ _ => rfl
    | jcc h1 _ _ => rw [hop] at h1; cases h1
    | label h1 => rfl
    | jmp h1 _ _ => rw [hop] at h1; cases h1
    | movNV h1 _ _ => rfl
    | frameExit h1 _ _ => rfl
  · exfalso
    have e : pcs[j] = last := by
      rw [List.getLast?_eq_getElem?, show pcs.length - 1 = j by omega, List.getElem?_eq_getElem hj] at hl
      exact Option.some.inj hl
    rw [e, hret] at hop
    cases hop

/-- **A propagation code has no `Store`.** -/
theorem prop_not_store {s : MachEv.State World} (h : OnProp P s) (r b : U8) (off : I32) :
    P.prog.opAt s.func s.m.pc ≠ some (.Store r b off) := by
  intro hop
  obtain ⟨ops, pcs, j, hj, hf, ⟨-, hsteps, ⟨last, hl, hret⟩, -⟩, hp⟩ := h
  rw [opAt_of hf, hp] at hop
  rcases Nat.lt_or_ge (j + 1) pcs.length with h | h
  · have hs := (hsteps j h).std fun op e hw => (by rw [hop] at e; cases e; exact hw)
    generalize pcs[j + 1] = q at hs
    cases hs with
    | cmp h1 _ _ => rw [hop] at h1; cases h1
    | jcc h1 _ _ => rw [hop] at h1; cases h1
    | label h1 => rw [hop] at h1; cases h1
    | jmp h1 _ _ => rw [hop] at h1; cases h1
    | movNV h1 _ _ => rw [hop] at h1; cases h1
    | frameExit h1 _ _ => rw [hop] at h1; cases h1
  · have e : pcs[j] = last := by
      rw [List.getLast?_eq_getElem?, show pcs.length - 1 = j by omega, List.getElem?_eq_getElem hj] at hl
      exact Option.some.inj hl
    rw [e, hret] at hop
    cases hop

end Exit

/-! ## Where the walk's `Store` goes -/

/-- An address `fs` below `p`, without wrap. -/
theorem entry_toNat {p w S : BitVec 64} {fs : Nat} (e : S = p + w) (hw : w.toInt = -(fs : Int))
    (lt : S.toNat + fs < 2 ^ 64) : p.toNat = S.toNat + fs := by
  have hc := BitVec.toInt_eq_toNat_cond w
  have hp := p.isLt
  have hwl := w.isLt
  have hs : S.toNat = (p.toNat + w.toNat) % 2 ^ 64 := by rw [e, BitVec.toNat_add]
  split at hc <;> omega

section Body
variable {P : WProg World} {sigs : Sigs} {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool}

/-- **A `Store` at the walk's position** may be written, and leaves the callers' frames and the stack limit alone. -/
theorem store_at_body {g : Nat} (F : FnFacts P g) (S : FnStat P abiReal sigs g) (G : MoveStat P g)
    (cs : CodeStatic P.prog P.tbl dep fl) (x86 : P.arch = MachEv.Arch.x86)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {s : MachEv.State World} (h : AtBody P g s)
    (I : FrInv abiReal P.prog P.tbl dep s) (Q : ProbeInv P.prog P.tbl dep s) (U : Up P dep s)
    (sep : MachEv.Separated MachEv.Arch.x86 abiReal s) (os : MachEv.OffSeparated abiReal P.prog s)
    (bs : MachEv.BinsSeparated abiReal s) {r b : U8} {off : I32}
    (hop : P.prog.opAt s.func s.m.pc = some (.Store r b off)) :
    StoreFacts P.prog dep s (s.m.addr b.val off) := by
  obtain ⟨-, eC, pin, _, _, _, _, _, pi, ci, ar0, w0, y, psT, lits, tr, i, hb, hA, ht, hlt, hT, hr, fa⟩ := h
  obtain ⟨Zn, _, _, co, zi, ⟨pctx, -, -⟩, -, -, -, tp⟩ := hb
  have hf : s.func = g := tp.1.trans F.func
  have hfn : P.prog.funcs[s.func]? = some (P.W g).mf.ops.val := by rw [hf]; exact F.code
  have hop' : (P.W g).mf.ops.val[s.m.pc]? = some (.Store r b off) := by rw [← opAt_of hfn]; exact hop
  obtain ⟨hs, cl, -, hI, hc, hclop, hctx, hsp⟩ := HeapStepRun.data_current tp hop'
    ⟨trivial, fun _ => nofun, fun _ => nofun⟩ (fun _ _ => nofun)
  rw [WalkStore.seen_store hc hclop] at co
  obtain ⟨cl', hc', o, -⟩ := hI.get _ _ (List.getElem?_eq_getElem (hI.lt hc))
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  have hstp := List.getElem?_eq_getElem (hI.lt hc)
  generalize (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]'(hI.lt hc) = stp at o hstp
  obtain ⟨-, hk, hfl, -⟩ := WalkStore.store_step cl hclop o
  -- the walk's step at it is accepted, and goes on
  obtain ⟨hpc, hs', z, iz, fz⟩ := BeamcProofs.CertCheck.WalkNext.tgtAt_next hA hT hr
  have rz := HeapStepRun.iter_float_run iz fz hr hstp hk hfl
  obtain ⟨hT', hi'⟩ := tgtAt_after hA ht hpc hs hT iz rz
  have pre := S.grow i pi ci ar0 w0 y psT lits hA hT
  have hw := BeamcProofs.CertCheck.WalkNext.iter_writes iz fz hr hstp hk hfl
  have nnv := BeamcProofs.CertCheck.NoNewValue.tgtAt_noNew (Reads.ofState s.m) hA ht hlt hi' hT hT' hr rz
    (BeamcProofs.CertCheck.Walk.applyWrites_grows (Reads.ofState s.m) hw).1
  have swf : SegWF (wArena y.1) (alloc.vec.Vec.deref stp.writes) := by
    have pr := BeamcProofs.CertCheck.Coh.wArena_prefix pre
    have wf0 : BeamcProofs.SsaSym.W.Arena.WF (wArena (P.W g).arF) := fun a n h =>
      fa.1 a n (BeamcProofs.CertCheck.AddSound.prefix_getElem? pr h)
    exact SegWF.mono pr (BeamcProofs.CertCheck.SegCheckSound.segWF_of_check_segment wf0 (G.chk ci hs) hstp)
  obtain ⟨reg, gpr⟩ : BeamcProofs.CertCheck.MachTotal.OpReady (P.W g).mf.ops.val s.m (.Store r b off) :=
    StepClass.opReady_of_class (cs.run.cs.classes _ _ _ _ hfn hop') trivial
  obtain ⟨E, esp, ectx, zone⟩ := WalkStore.storeZone_of_walk cl hclop hstp o iz fz hr pre S.room hop' reg gpr
    (ecsr := eC) (sp := pin.sp) (ctx := pin.ctx)
    (BeamcProofs.CertCheck.Walk.CohAtP.imp (fun _ hP => hP.1.1) co) hctx hsp fa (EmptyWire.facts_at hA ht hi' hT' rz).1
    swf nnv
  rw [S.mabi] at zi
  have win := RunGuard.sp_window (Q.window cs.probe)
  have mk : ∀ dep' : Nat → Nat → Bool, pin.sp.toNat = entrySlot P.prog dep' s →
      StoreFacts P.prog dep' s (s.m.addr b.val off) := fun dep' link =>
    WalkStore.store_of_zone zone zi esp (ectx.trans pctx) sep os bs link
      (by have := win.1; unfold entrySlot; omega) Q.big
  -- the producer's offset, and the machine's frame
  obtain ⟨-, _, c2, d, -, I2, hc2, -, -, hsp2, en, -⟩ := id tp
  rw [(I2.ok _ _ hc2).pb.2.ri, S.ri.1, x86] at hsp2
  have hd : d.bv.toInt = d.val := rfl
  have top := I.chain.top
  have lt := s.stackTop.isLt
  have down : entrySlot P.prog (fun _ _ => false) s = (s.m.regs MachEv.Arch.x86.spReg).toNat :=
    entrySlot_down (prog := P.prog) (dep := fun _ _ => false) (s := s) rfl
  rcases en with h0 | ⟨hd', hen⟩
  · have ge : (s.m.regs MachEv.Arch.x86.spReg).toNat ≤ entrySlot P.prog dep s := by unfold entrySlot; omega
    have e0 := entry_toNat (fs := 0) hsp2 (by rw [hd, h0]; rfl) (by omega)
    have k := mk (fun _ _ => false) (by rw [down]; omega)
    refine ⟨k.keeps, fun i hi => (k.low i hi).imp_left fun h => ?_, k.limit, k.exc⟩
    rw [down] at h
    omega
  · rcases U hen with hdep | ha
    · have eu := entrySlot_up (prog := P.prog) hdep
      rw [hf, frame] at eu
      exact mk dep (by rw [eu]; exact entry_toNat hsp2 (by rw [hd, hd']) (by omega))
    · exfalso
      obtain ⟨op, ho, h⟩ := afterExit_op ha
      have eop : op = .Store r b off := Option.some.inj (ho.symm.trans hop)
      subst eop
      rcases h with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
      · exact h
      all_goals cases h

end Body

/-! ## Along the run -/

/-- **What holds at every position of a followed run**: the frames, the stack limit, the entered activation's frame, and
the memory's regions apart. -/
structure RunHere (P : WProg World) (dep : Nat → Nat → Bool) (s : MachEv.State World) : Prop where
  frames : FrInv abiReal P.prog P.tbl dep s
  probe : ProbeInv P.prog P.tbl dep s
  up : Up P dep s
  heap : HeapHere MachEv.Arch.x86 abiReal s
  off : MachEv.OffSeparated abiReal P.prog s
  bins : MachEv.BinsSeparated abiReal s
  extra : MachEv.XExtraSep abiReal P.prog s

/-- **What a `Store` inside a cold stub is owed** (named premise; T6, G7): asked of a followed run only, with what holds
at the position. -/
def StubStore (P : WProg World) (dep : Nat → Nat → Bool) (σ0 : State World) (s0 : MachEv.State World) : Prop :=
  ∀ (τ : Traj (edgeW P abiReal) s0) n j, InLen τ.len n → j ≤ n → SoFar σ0 τ → FollowedTo σ0 τ n → InStub P τ.st j →
    RunHere P dep (τ.st j) → ∀ r b off, P.prog.opAt (τ.st j).func (τ.st j).m.pc = some (.Store r b off) →
      b.val ≠ 4 → StoreFacts P.prog dep (τ.st j) ((τ.st j).m.addr b.val off)

section Run
variable {P : WProg World} {s0 : MachEv.State World} {σ0 : State World} {row : MachEv.AbiRow} {sigs : Sigs}
  {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool} {cert : MachRel.Cert}

private theorem handler_no_store_or_exit {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}
    (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {i j : Nat}
    (hin : InLen τ.len j) (hij : i < j) (hj9 : j < i + 9)
    (hres : AtHandlerResolver P (τ.st i)) (z : (τ.st (i + 1)).m.regs P.arch.retReg = 0) :
    (∀ r bs off, P.prog.opAt (τ.st j).func (τ.st j).m.pc ≠ some (.Store r bs off)) ∧
      ∀ f, P.prog.opAt (τ.st j).func (τ.st j).m.pc ≠ some (.FrameExit f) := by
  obtain ⟨⟨c, hcal, hcr⟩, q, hq, hshape⟩ := hres
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal (τ.step i (hin.le (by omega)))
  obtain ⟨hres', -, -⟩ := hrow
  rw [hP.next c hcr] at hres'
  obtain ⟨hpc1, hfn1, -⟩ := hres'
  obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i).func]? = some ops := by
    cases hf' : P.prog.funcs[(τ.st i).func]? with
    | some ops => exact ⟨ops, rfl⟩
    | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal
  have hmf := hP.ops _ _ hops
  obtain ⟨hlp, hbelow, huniq, _⟩ := hP.tramp _ _ hops
  subst hmf
  obtain ⟨hcmp0, l_rerr, l_chk, h1, lp_rerr, d_nv, imm_nv, imm_chk,
    hj1, hlp_rerr, hlbl_rerr, _, hmov, _, hjmp, hlbl_chk, hcmp1, _, hj2⟩ :=
    MacroWindow.resolver_tramp_spec hshape hlp hbelow
  have at_ : ∀ m, P.prog.opAt (τ.st i).func m = (P.W (τ.st i).func).mf.ops.val[m]? := by
    intro m; simp [MachEv.Prog.opAt, hops]
  have ho1 : P.prog.opAt (τ.st (i + 1)).func (τ.st (i + 1)).m.pc =
      some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by
    rw [hfn1, hpc1, at_, hq]; exact hcmp0
  rcases Nat.lt_or_ge j (i + 2) with hlt | hge
  · obtain rfl : j = i + 1 := by omega
    exact ⟨(fun _ _ _ h => by rw [ho1] at h; cases h), (fun _ h => by rw [ho1] at h; cases h)⟩
  obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1 (τ.step (i + 1) (hin.le (by omega)))
  have f2 : (τ.st (i + 2)).func = (τ.st i).func := by rw [e2]; exact hfn1
  have p2 : (τ.st (i + 2)).m.pc = (τ.st i).m.pc + 2 := by rw [e2]; simp [MState.adv, MState.setFlags, hpc1]
  have ho2 : P.prog.opAt (τ.st (i + 2)).func (τ.st (i + 2)).m.pc = some (.Jcc .Eq l_rerr) := by
    rw [f2, p2, at_, hq]; exact hj1
  rcases Nat.lt_or_ge j (i + 3) with hlt | hge
  · obtain rfl : j = i + 2 := by omega
    exact ⟨(fun _ _ _ h => by rw [ho2] at h; cases h), (fun _ h => by rw [ho2] at h; cases h)⟩
  have hcond2 : (τ.st (i + 2)).m.condition .Eq = some true := by
    rw [e2]; simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
    rw [hP.cret, z]; simp
  obtain ⟨q3, hq3_lbl, e3⟩ := MacroWindow.local_step_jccTaken (by rw [f2]; exact hops) ho2 hcond2
    (τ.step (i + 2) (hin.le (by omega)))
  have hq3_eq : q3 = lp_rerr.val := by
    obtain ⟨l', hl', heq⟩ := hlp.2 l_rerr.val lp_rerr hlp_rerr hlbl_rerr
    rcases heq with heq | _
    · exact huniq l_rerr q3 lp_rerr.val hq3_lbl (by rwa [UScalar.eq_of_val_eq heq] at hl')
    · have := hbelow q3 l_rerr hq3_lbl; have := hlp.1; omega
  have f3 : (τ.st (i + 3)).func = (τ.st i).func := by rw [e3]; exact f2
  have p3 : (τ.st (i + 3)).m.pc = lp_rerr.val := by rw [e3]; exact hq3_eq
  have ho3 : P.prog.opAt (τ.st (i + 3)).func (τ.st (i + 3)).m.pc = some (.Label l_rerr) := by
    rw [f3, p3, at_, ← hq3_eq]; exact hq3_lbl
  rcases Nat.lt_or_ge j (i + 4) with hlt | hge
  · obtain rfl : j = i + 3 := by omega
    exact ⟨(fun _ _ _ h => by rw [ho3] at h; cases h), (fun _ h => by rw [ho3] at h; cases h)⟩
  have e4 := MacroWindow.local_step_label (by rw [f3]; exact hops) ho3 (τ.step (i + 3) (hin.le (by omega)))
  have f4 : (τ.st (i + 4)).func = (τ.st i).func := by rw [e4]; exact f3
  have p4 : (τ.st (i + 4)).m.pc = lp_rerr.val + 1 := by rw [e4]; simp [MState.adv, p3]
  have ho4 : P.prog.opAt (τ.st (i + 4)).func (τ.st (i + 4)).m.pc = some (.MovRI d_nv imm_nv) := by
    rw [f4, p4, at_]; exact hmov
  rcases Nat.lt_or_ge j (i + 5) with hlt | hge
  · obtain rfl : j = i + 4 := by omega
    exact ⟨(fun _ _ _ h => by rw [ho4] at h; cases h), (fun _ h => by rw [ho4] at h; cases h)⟩
  have e5 := MacroWindow.local_step_movRI (by rw [f4]; exact hops) ho4 (τ.step (i + 4) (hin.le (by omega)))
  have f5 : (τ.st (i + 5)).func = (τ.st i).func := by rw [e5]; exact f4
  have p5 : (τ.st (i + 5)).m.pc = lp_rerr.val + 2 := by rw [e5]; simp [MState.adv, MState.set]; omega
  have ho5 : P.prog.opAt (τ.st (i + 5)).func (τ.st (i + 5)).m.pc = some (.Jmp l_chk) := by
    rw [f5, p5, at_]; exact hjmp
  rcases Nat.lt_or_ge j (i + 6) with hlt | hge
  · obtain rfl : j = i + 5 := by omega
    exact ⟨(fun _ _ _ h => by rw [ho5] at h; cases h), (fun _ h => by rw [ho5] at h; cases h)⟩
  obtain ⟨q6, hq6_lbl, e6⟩ := MacroWindow.local_step_jmp (by rw [f5]; exact hops) ho5
    (τ.step (i + 5) (hin.le (by omega)))
  have hq6_eq : q6 = q.val + 4 := huniq l_chk q6 (q.val + 4) hq6_lbl hlbl_chk
  have f6 : (τ.st (i + 6)).func = (τ.st i).func := by rw [e6]; exact f5
  have p6 : (τ.st (i + 6)).m.pc = q.val + 4 := by rw [e6]; exact hq6_eq
  have ho6 : P.prog.opAt (τ.st (i + 6)).func (τ.st (i + 6)).m.pc = some (.Label l_chk) := by
    rw [f6, p6, at_]; exact hlbl_chk
  rcases Nat.lt_or_ge j (i + 7) with hlt | hge
  · obtain rfl : j = i + 6 := by omega
    exact ⟨(fun _ _ _ h => by rw [ho6] at h; cases h), (fun _ h => by rw [ho6] at h; cases h)⟩
  have e7 := MacroWindow.local_step_label (by rw [f6]; exact hops) ho6 (τ.step (i + 6) (hin.le (by omega)))
  have f7 : (τ.st (i + 7)).func = (τ.st i).func := by rw [e7]; exact f6
  have p7 : (τ.st (i + 7)).m.pc = q.val + 5 := by rw [e7]; simp [MState.adv, p6]
  have ho7 : P.prog.opAt (τ.st (i + 7)).func (τ.st (i + 7)).m.pc =
      some (.CmpRI (P.W (τ.st i).func).p0.ri.cret imm_chk) := by
    rw [f7, p7, at_]; exact hcmp1
  rcases Nat.lt_or_ge j (i + 8) with hlt | hge
  · obtain rfl : j = i + 7 := by omega
    exact ⟨(fun _ _ _ h => by rw [ho7] at h; cases h), (fun _ h => by rw [ho7] at h; cases h)⟩
  obtain rfl : j = i + 8 := by omega
  obtain ⟨-, e8⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho7 (τ.step (i + 7) (hin.le (by omega)))
  have ho8 : P.prog.opAt (τ.st (i + 8)).func (τ.st (i + 8)).m.pc = some (.Jcc .Eq h1) := by
    rw [show (τ.st (i + 8)).func = (τ.st i).func by rw [e8]; exact f7,
        show (τ.st (i + 8)).m.pc = q.val + 6 by rw [e8]; simp [MState.adv, MState.setFlags, p7],
        at_]; exact hj2
  exact ⟨(fun _ _ _ h => by rw [ho8] at h; cases h), (fun _ h => by rw [ho8] at h; cases h)⟩

/-- **Where a `Store` at a position of a followed run goes.** -/
theorem store_run (b : Boot P abiReal cert s0 σ0) (S : ProgStat P abiReal row sigs)
    (G : ∀ g, g < P.nfun → MoveStat P g) (cs : CodeStatic P.prog P.tbl dep fl) (x86 : P.arch = MachEv.Arch.x86)
    (frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val) (stub : StubStore P dep σ0 s0)
    {τ : Traj (edgeW P abiReal) s0} {n j : Nat} (hin : InLen τ.len n) (hj : j ≤ n)
    (run : ∀ k, k ≤ n → (τ.st k).outcome = .running) (so : SoFar σ0 τ) (H : FollowedTo σ0 τ n)
    (R : RunHere P dep (τ.st j)) (r bs : U8) (off : I32)
    (hop : P.prog.opAt (τ.st j).func (τ.st j).m.pc = some (.Store r bs off)) (hb : bs.val ≠ 4) :
    StoreFacts P.prog dep (τ.st j) ((τ.st j).m.addr bs.val off) := by
  by_cases nS : InStub P τ.st j
  · exact stub τ n j hin hj so H nS R r bs off hop hb
  by_cases nW : InWindow P τ.st j
  · exfalso
    obtain ⟨-, op, ho, h⟩ := window_op S.prod (hin.le hj) nW
    have eop : op = .Store r bs off := Option.some.inj (ho.symm.trans hop)
    subst eop
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  by_cases nH : InHandler P τ.st j
  · obtain ⟨i, h1, h2, hres, z⟩ := nH
    exact absurd hop ((handler_no_store_or_exit S.prod (hin.le hj) h1 (by omega : j < i + 9) hres z).1 r bs off)
  rcases here_followed b S hin hj run H nS nW nH with ⟨g, h⟩ | h
  · have hg := h.1
    exact store_at_body (S.facts g hg) (S.fn g hg) (G g hg) cs x86 (frame g hg) h R.frames R.probe R.up R.heap.sep
      R.off R.bins hop
  · exact absurd hop (prop_not_store h r bs off)

/-- **What follows a `FrameExit` of a followed run.** -/
theorem afterExit_run (b : Boot P abiReal cert s0 σ0) (S : ProgStat P abiReal row sigs)
    {τ : Traj (edgeW P abiReal) s0} {n j : Nat} (hin : InLen τ.len n) (hj : j ≤ n)
    (run : ∀ k, k ≤ n → (τ.st k).outcome = .running) (so : SoFar σ0 τ) (H : FollowedTo σ0 τ n) (f : U32)
    (hop : P.prog.opAt (τ.st j).func (τ.st j).m.pc = some (.FrameExit f)) (t : MachEv.State World)
    (fn : t.func = (τ.st j).func) (pc : t.m.pc = (τ.st j).m.pc + 1) : AfterExit P t := by
  by_cases nS : InStub P τ.st j
  · exfalso
    obtain ⟨op, ho, hs⟩ := so.stub j (hin.le hj) nS
    exact hs.2.2.2.1 f (Option.some.inj (ho.symm.trans hop))
  by_cases nW : InWindow P τ.st j
  · exact absurd hop (window_not_exit S.prod (hin.le hj) nW f)
  by_cases nH : InHandler P τ.st j
  · obtain ⟨i, h1, h2, hres, z⟩ := nH
    exact absurd hop ((handler_no_store_or_exit S.prod (hin.le hj) h1 (by omega : j < i + 9) hres z).2 f)
  rcases here_followed b S hin hj run H nS nW nH with ⟨g, h⟩ | h
  · exact afterExit_body (S.facts g h.1) (S.fn g h.1).table h hop fn pc
  · exact afterExit_prop h hop fn pc

theorem tblFacts_of (S : ProgStat P abiReal row sigs) (x86 : P.arch = MachEv.Arch.x86) : TblFacts P.tbl := by
  obtain ⟨_, _, _, e⟩ := S.tbl
  rw [e, x86]
  exact RunGuard.tblFacts_abiTable

theorem limFacts_of (S : ProgStat P abiReal row sigs) : LimFacts P.tbl := by
  obtain ⟨_, _, _, e⟩ := S.tbl
  rw [e]
  exact limFacts_abiTable

/-- The memory half of `RunHere`, at a position of a run whose steps before it are known (`MemRun`). -/
theorem memHere (b : Boot P abiReal cert s0 σ0) (x86 : P.arch = MachEv.Arch.x86) {τ : Traj (edgeW P abiReal) s0}
    {j : Nat} (hin : InLen τ.len j) (M : MemRun τ j) :
    HeapHere MachEv.Arch.x86 abiReal (τ.st j) ∧ MachEv.OffSeparated abiReal P.prog (τ.st j) ∧
      MachEv.BinsSeparated abiReal (τ.st j) ∧ MachEv.XExtraSep abiReal P.prog (τ.st j) := by
  obtain ⟨h1, h2, h3, h4⟩ := memAll_run b j hin M
  rw [x86] at h1
  exact ⟨h1, h2.2, h3.2, h4⟩

/-- **`RunHere` at the boot.** -/
theorem here_zero (b : Boot P abiReal cert s0 σ0) (cs : CodeStatic P.prog P.tbl dep fl)
    (x86 : P.arch = MachEv.Arch.x86) {τ : Traj (edgeW P abiReal) s0} (hin : InLen τ.len 0) (M : MemRun τ 0) :
    RunHere P dep (τ.st 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := memHere b x86 hin M
  obtain ⟨_, _, _, _, init, -⟩ := b.boot
  rw [x86] at init
  have en : s0.entered = false := init.2.2.2.2.1
  refine ⟨?_, ?_, ?_, h1, h2, h3, h4⟩
  · rw [τ.start]; exact RunGuard.frInv_init cs.run init
  · rw [τ.start]; exact .init cs.run init
  · rw [τ.start]
    intro e
    rw [en] at e
    cases e

/-- **`RunHere` after one more step**: where its `Store` goes and what follows its `FrameExit`, given. -/
theorem here_next (b : Boot P abiReal cert s0 σ0) (S : ProgStat P abiReal row sigs)
    (cs : CodeStatic P.prog P.tbl dep fl) (x86 : P.arch = MachEv.Arch.x86) {τ : Traj (edgeW P abiReal) s0} {j : Nat}
    (hin : InLen τ.len (j + 1)) (M : MemRun τ (j + 1)) (R : RunHere P dep (τ.st j))
    (store : ∀ (r bs : U8) (off : I32), P.prog.opAt (τ.st j).func (τ.st j).m.pc = some (.Store r bs off) →
      bs.val ≠ 4 → StoreFacts P.prog dep (τ.st j) ((τ.st j).m.addr bs.val off))
    (exit : ∀ f : U32, P.prog.opAt (τ.st j).func (τ.st j).m.pc = some (.FrameExit f) → ∀ t : MachEv.State World,
      t.func = (τ.st j).func → t.m.pc = (τ.st j).m.pc + 1 → AfterExit P t)
    (run : (τ.st (j + 1)).outcome = .running) : RunHere P dep (τ.st (j + 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := memHere b x86 hin M
  have h : MachEvStep P.arch abiReal P.prog P.tbl P.runtime (τ.st j) (τ.ev j) (τ.st (j + 1)) := τ.step j hin
  rw [x86] at h
  have w := RunGuard.store_of cs R.frames R.probe store R.off R.bins
  exact ⟨R.frames.step cs.run (tblFacts_of S x86) R.extra (fun r b off ho => (w r b off ho).low) cs.noDiv h run,
    R.probe.step cs.run cs.probe (limFacts_of S) R.frames R.extra (fun r b off ho => (w r b off ho).limit) cs.noDiv h
      run,
    up_step cs.run R.frames R.up exit h, h1, h2, h3, h4⟩

/-- **`RunHere` at every position of a followed run**, from the boot. -/
theorem runHere (b : Boot P abiReal cert s0 σ0) (S : ProgStat P abiReal row sigs)
    (G : ∀ g, g < P.nfun → MoveStat P g) (cs : CodeStatic P.prog P.tbl dep fl) (x86 : P.arch = MachEv.Arch.x86)
    (frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val) (stub : StubStore P dep σ0 s0)
    {τ : Traj (edgeW P abiReal) s0} {n : Nat} (hin : InLen τ.len n)
    (run : ∀ k, k ≤ n → (τ.st k).outcome = .running) (so : SoFar σ0 τ) (H : FollowedTo σ0 τ n) :
    ∀ j, j ≤ n → RunHere P dep (τ.st j) := by
  intro j
  induction j with
  | zero => exact fun hj => here_zero b cs x86 (hin.le hj) ((so.mem n hin).le hj)
  | succ j ih =>
    intro hj
    have hj' := Nat.le_of_succ_le hj
    have R := ih hj'
    exact here_next b S cs x86 (hin.le hj) ((so.mem n hin).le hj) R
      (store_run b S G cs x86 frame stub hin hj' run so H R) (afterExit_run b S hin hj' run so H) (run _ hj)

/-- **`RunHere` at every running position of a run** of which it is known what its steps did (`SoFar`): the run up to
the position before is followed (`SoFar.before`). -/
theorem hereAll (b : Boot P abiReal cert s0 σ0) (S : ProgStat P abiReal row sigs)
    (G : ∀ g, g < P.nfun → MoveStat P g) (cs : CodeStatic P.prog P.tbl dep fl) (x86 : P.arch = MachEv.Arch.x86)
    (frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val) (stub : StubStore P dep σ0 s0)
    {τ : Traj (edgeW P abiReal) s0} (so : SoFar σ0 τ) :
    ∀ {n : Nat}, InLen τ.len n → (τ.st n).outcome = .running → RunHere P dep (τ.st n)
  | 0, hin, _ => here_zero b cs x86 hin (so.mem 0 hin)
  | n + 1, hin, run => by
    have hn : InLen τ.len n := hin.le (Nat.le_succ n)
    have runs : ∀ k, k ≤ n → ((upto τ n hn).st k).outcome = .running := fun k hk =>
      running_of_step (τ := τ) (hin.le (Nat.succ_le_succ hk))
    have R := hereAll b S G cs x86 frame stub so hn (runs n (Nat.le_refl n))
    exact here_next b S cs x86 hin (so.mem (n + 1) hin) R
      (store_run (τ := upto τ n hn) b S G cs x86 frame stub (inLen_upto n) (Nat.le_refl n) runs (so.cut hn)
        (so.before n hin) R)
      (afterExit_run (τ := upto τ n hn) b S (inLen_upto n) (Nat.le_refl n) runs (so.cut hn) (so.before n hin)) run

/-- **Inside a resolver's call the answer is known** (`IndInv`) at every position of a run where the frames hold. -/
theorem ind_run (b : Boot P abiReal cert s0 σ0) (cs : CodeStatic P.prog P.tbl dep fl)
    (x86 : P.arch = MachEv.Arch.x86) {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (K : Keys P unpack exportOf) {τ : Traj (edgeW P abiReal) s0}
    {n : Nat} (hin : InLen τ.len n) (run : ∀ k, k ≤ n → (τ.st k).outcome = .running)
    (R : ∀ j, j ≤ n → RunHere P dep (τ.st j)) :
    ∀ j, j ≤ n → RunInd.IndInv P.prog P.tbl (τ.st j) := by
  obtain ⟨_, _, _, _, init, -⟩ := b.boot
  intro j
  induction j with
  | zero =>
    intro _
    rw [τ.start]
    exact .zero init.2.1
  | succ j ih =>
    intro hj
    have hj' := Nat.le_of_succ_le hj
    have h : MachEvStep P.arch abiReal P.prog P.tbl P.runtime (τ.st j) (τ.ev j) (τ.st (j + 1)) :=
      τ.step j (hin.le hj)
    rw [x86] at h
    exact (ih hj').step cs.run K.rows (R j hj').frames h (run (j + 1) hj)

/-- **`RunsOwe.writes`**: the next step of a followed run writes only what may be written. -/
theorem writes_owed {mabi : MachEv.Abi} (real : mabi = abiReal) (b : Boot P mabi cert s0 σ0)
    (S : ProgStat P mabi row sigs) (G : ∀ g, g < P.nfun → MoveStat P g) (cs : CodeStatic P.prog P.tbl dep fl)
    (x86 : P.arch = MachEv.Arch.x86) (frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (stub : StubStore P dep σ0 s0) {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (K : Keys P unpack exportOf) (τ : Traj (edgeW P mabi) s0)
    (n : Nat) (hn : InLen τ.len n)
    (run : (τ.st n).outcome = .running) (so : SoFar σ0 (upto τ n hn)) (H : FollowedTo σ0 (upto τ n hn) n)
    (os : MachEv.OffSeparated mabi P.prog (τ.st n)) (bs : MachEv.BinsSeparated mabi (τ.st n))
    (xs : MachEv.XExtraSep mabi P.prog (τ.st n)) : MachEv.StepWritesKeep P.arch mabi P.prog (τ.st n) := by
  subst real
  have runs : ∀ k, k ≤ n → ((upto τ n hn).st k).outcome = .running := by
    intro k hk
    rcases Nat.lt_or_ge k n with h | h
    · exact running_of_step (τ := τ) (hn.le h)
    · obtain rfl : k = n := by omega
      exact run
  have here := runHere (τ := upto τ n hn) b S G cs x86 frame stub (inLen_upto n) runs so H
  have R : RunHere P dep (τ.st n) := here n (Nat.le_refl n)
  have J : RunInd.IndInv P.prog P.tbl (τ.st n) :=
    ind_run (τ := upto τ n hn) b cs x86 K (inLen_upto n) runs here n (Nat.le_refl n)
  rw [x86]
  exact RunGuard.stepWritesKeep_of_store cs R.frames J R.probe
    (store_run (τ := upto τ n hn) b S G cs x86 frame stub (inLen_upto n) (Nat.le_refl n) runs so H R) os bs xs

end Run

end BeamcProofs.RouteB.Checker.StoreRun

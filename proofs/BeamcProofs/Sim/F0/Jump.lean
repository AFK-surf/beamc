/-
# F0 templates: `jump`

Table entry `jump: Moves; Edge; Trap* | Jmp t, or fall into Label t (E(t)[params := args] holds),
or into unlabelled single-entry t (params = args)` (`table.rs`).

The lowered row of `Jump target args` is `condBr (.constant (.bool true)) e e` with
`e = CoreToFullSsa.edge … target args` (`termBlockExt`). The source writes the target's
parameters from the arguments, read together, and goes to the target block (charging a reduction
on a backward edge: the only possible event is `evYield`, which `eraseInternalEvents` drops).

**Certificate** (`JumpRowOk`): the moves, the edge ops (`EdgeOps`: nothing, a `Label`, or a
`Jmp` to a `Label`), the target's boundary op, and for every value located at the target its
source before the moves: a parameter's argument, or the value itself.

**Lemma** (`jump_top`): the source steps with no language-level events to the target's first row,
the Mach state runs the template without events, and `MachRel` holds there.
-/
import BeamcProofs.Sim.F0.Shared
import BeamcProofs.Sim.F0.Boundary
import BeamcProofs.Opt.Extracted.CoreToFullSsaExt
import BeamcProofs.Opt.FullPassSound.Trace

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot slot_injective blockPc)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open MachEv MachRel

variable {W : Type}
variable {runtime : Runtime W}

/-! ## The source side -/

/-- A jump is a step to the target row of the same frame, with no language-level events. -/
theorem jump_spec (runtime : Runtime W) (u : FullMachine.State W) (target : Nat) :
    ∃ tr u', FullMachine.jump runtime u target = .next tr u' ∧ eraseInternalEvents tr = [] ∧
      u'.frame.point = { u.frame.point with pc := target } ∧ u'.frame.regs = u.frame.regs ∧
      u'.frame.handlers = u.frame.handlers ∧ u'.frame.caught = u.frame.caught ∧
      u'.stack = u.stack ∧ u'.process.world = u.process.world ∧
      u'.process.mailbox = u.process.mailbox := by
  unfold FullMachine.jump
  split
  · obtain ⟨tr, reds, hc, htr⟩ := charge_spec runtime.sliceReds u.process.reds 1
    simp only [State.charge, hc]
    exact ⟨_, _, rfl, htr, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Reads of defined operands, gathered by `mapM`. -/
theorem mapM_reads {regs : RegFile} (g : Nat × Operand → Option (Nat × FullVal))
    (hg : ∀ q, g q = (q.2.read regs).map (q.1, ·)) :
    ∀ (qs : List (Nat × Operand)), (∀ q ∈ qs, ∃ v, q.2.read regs = some v) →
      ∃ vals, qs.mapM g = some vals ∧
        List.Forall₂ (fun q p => p.1 = q.1 ∧ q.2.read regs = some p.2) qs vals
  | [], _ => ⟨[], rfl, .nil⟩
  | q :: qs, defined => by
    obtain ⟨v, hv⟩ := defined q (List.mem_cons_self ..)
    obtain ⟨vals, hvals, rel⟩ := mapM_reads g hg qs (fun q' h => defined q' (List.mem_cons_of_mem _ h))
    refine ⟨(q.1, v) :: vals, ?_, .cons ⟨rfl, hv⟩ rel⟩
    simp [List.mapM_cons, hg, hv, hvals]

/-- Writes of distinct slots, read back. -/
theorem foldl_write_out (w : RegFile → Nat × FullVal → RegFile)
    (hw : ∀ r p, w r p = r.write p.1 p.2) :
    ∀ (ps : List (Nat × FullVal)) (regs : RegFile) (d : Nat), (∀ p ∈ ps, p.1 ≠ d) →
      ps.foldl w regs d = regs d
  | [], _, _, _ => rfl
  | p :: ps, regs, d, out => by
    rw [List.foldl_cons, foldl_write_out w hw ps _ d (fun q h => out q (List.mem_cons_of_mem _ h)),
      hw]
    simp [RegFile.write, out p (List.mem_cons_self ..)]

theorem foldl_write_in (w : RegFile → Nat × FullVal → RegFile)
    (hw : ∀ r p, w r p = r.write p.1 p.2) :
    ∀ (ps : List (Nat × FullVal)) (regs : RegFile), (ps.map Prod.fst).Nodup →
      ∀ p ∈ ps, ps.foldl w regs p.1 = some p.2
  | [], _, _, p, h => by cases h
  | q :: ps, regs, nd, p, hp => by
    rw [List.foldl_cons]
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [foldl_write_out w hw ps _ p.1 (fun r hr e => nd.1 (e ▸ List.mem_map_of_mem hr)), hw]
      simp [RegFile.write]
    · exact foldl_write_in w hw ps _ nd.2 p hp

/-- An edge whose operands are defined writes their values to its slots and jumps. -/
theorem execEdge_spec (runtime : Runtime W) (u : FullMachine.State W) (e : Edge)
    (defined : ∀ q ∈ e.arguments, ∃ v, q.2.read u.frame.regs = some v) :
    ∃ pairs : List (Nat × FullVal),
      List.Forall₂ (fun (q : Nat × Operand) (p : Nat × FullVal) =>
          p.1 = q.1 ∧ q.2.read u.frame.regs = some p.2) e.arguments pairs ∧
      execEdge runtime u e = FullMachine.jump runtime
        (u.withRegs (pairs.foldl (fun (r : RegFile) (p : Nat × FullVal) => r.write p.1 p.2)
          u.frame.regs)) e.target := by
  obtain ⟨pairs, hpairs, related⟩ := mapM_reads (regs := u.frame.regs)
    (fun q => (q.2.read u.frame.regs).map (q.1, ·)) (fun _ => rfl) e.arguments defined
  refine ⟨pairs, related, ?_⟩
  unfold execEdge
  split
  · rename_i heq
    exact absurd (hpairs.symm.trans heq) (by simp)
  · rename_i args heq
    obtain rfl : pairs = args := Option.some.inj (hpairs.symm.trans heq)
    rfl

theorem map_fst_of_forall₂ {l₁ : List (Nat × Operand)} {l₂ : List (Nat × FullVal)}
    (h : List.Forall₂ (fun (q : Nat × Operand) (p : Nat × FullVal) => p.1 = q.1) l₁ l₂) :
    l₂.map Prod.fst = l₁.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, h, ih]

/-! ## The certificate -/

/-- Whether an op is a `Label`. -/
def isLabelOp : mach.MachOp → Bool
  | .Label _ => true
  | _ => false

/-- `skip_labels`: the first op from `k` on that is not a `Label`. -/
def skipLabels (ops : List mach.MachOp) (k : Nat) : Nat :=
  if h : k < ops.length then
    if isLabelOp ops[k] then skipLabels ops (k + 1) else k
  else k
termination_by ops.length - k

theorem le_skipLabels (ops : List mach.MachOp) (k : Nat) : k ≤ skipLabels ops k := by
  induction k using skipLabels.induct ops with
  | case1 k h hl ih => rw [skipLabels, dif_pos h, if_pos hl]; omega
  | case2 k h hl => rw [skipLabels, dif_pos h, if_neg hl]
  | case3 k h => rw [skipLabels, dif_neg h]

/-- The edge ops from op `p`: nothing, fall-through `Label`s, or a `Jmp` to `Label`s; the target
boundary is `kt`. -/
def EdgeOps (ops : List mach.MachOp) (p kt : Nat) : Prop :=
  kt = p ∨ (∃ l, ops[p]? = some (.Label l) ∧ kt = skipLabels ops p) ∨
    (∃ l q l', ops[p]? = some (.Jmp l) ∧ LabelAt ops l q ∧ ops[q]? = some (.Label l') ∧
      (kt = q + 1 ∨ kt = skipLabels ops q))

/-- A `Jmp` to a `Label` (and any consecutive `Label`s) from op `p`; the target boundary is `kt`. -/
def JmpEdge (ops : List mach.MachOp) (p kt : Nat) : Prop :=
  ∃ l q l', ops[p]? = some (.Jmp l) ∧ LabelAt ops l q ∧ ops[q]? = some (.Label l') ∧ kt = skipLabels ops q

/-- **The certificate of a `Jump target args` row** at `pc` of function `g`, `tpc` the target's
first row. `empty` says whether the instance has no op at all (no moves, no edge ops: the Rust
checker's edge without code, `matcher.rs:1583-1603`); only such an instance needs the next row's
boundary to be further along (`RowCert`'s rank). A nonempty instance names how it moves (moves, a
fall-through label past the boundary, or a `Jmp`).

A hand-written Lean mirror of the linear checker's entry `Form::Jump` (`table.rs:339`)
(`crates/beamc-core/src/mach_verify/linear/`). That the extracted `linear_check` accepting implies
it is the open scoreboard row `VERIFY-LINEAR-ROWS`. -/
structure JumpRowOk (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) (fc : FuncCert) (pc : Nat)
    (params args : List ssa.ValId) (tpc : Nat) (empty : Bool) : Prop where
  ops : ∃ ops k moves kt, prog.funcs[g]? = some ops ∧ fc.opAt pc = some k ∧
    (∀ i (h : i < moves.length), ops[k + i]? = some moves[i]) ∧
    (MovesOk arch abi prog g moves) ∧
    EdgeOps ops (k + moves.length) kt ∧ fc.opAt tpc = some kt ∧
    (empty = true → moves = [] ∧ kt = k) ∧
    (empty = false → moves ≠ [] ∨ kt ≠ k + moves.length ∨ JmpEdge ops (k + moves.length) kt) ∧
    ∀ id l', fc.loc tpc id = some l' → ∃ l, SrcOk arch abi prog g (Src.ofVLoc l') ∧
      movesSrc arch moves (Src.ofVLoc l') = Src.ofVLoc l ∧
      ((id ∉ params ∧ fc.loc pc id = some l) ∨
        (∃ (j : Nat) (a : ssa.ValId), params[j]? = some id ∧ args[j]? = some a ∧
          fc.loc pc a = some l))

/-! ## The template -/

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-- Consecutive `Label` ops run as local no-ops. -/
theorem skipLabels_run {tbl : AbiTable W} {runtime : Runtime W} {ops : List mach.MachOp}
    (pok : ProgOk prog) (running : s.outcome = .running) (hops : prog.funcs[s.func]? = some ops) :
    ∀ k (m : MState), m.pc = k →
      ∃ m', Run arch abi prog tbl runtime { s with m := m } [] { s with m := m' } ∧
        m'.pc = skipLabels ops k ∧ m'.regs = m.regs ∧ m'.mem = m.mem ∧ m'.env = m.env := by
  intro k
  induction k using skipLabels.induct ops with
  | case1 k h hl ih =>
    intro m hpc
    cases hop : ops[k] with
    | Label l =>
      have hl' : ops[m.pc]? = some (.Label l) := by
        rw [hpc, List.getElem?_eq_getElem h, hop]
      have e1 : MachEvStep arch abi prog tbl runtime { s with m := m } [] { s with m := m.adv } :=
        .localOp running hops (.label hl') (.of_mem rfl)
      have d1 : Det arch abi prog tbl runtime { s with m := m } [] { s with m := m.adv } :=
        step_local' (s := { s with m := m }) pok running hops (.label hl')
          (wkAt_ops (s := { s with m := m }) hops hl' (by simp [Quiet]))
      obtain ⟨m', r', pc', regs', mem', env'⟩ := ih m.adv (by show m.pc + 1 = k + 1; omega)
      refine ⟨m', by simpa using (Run.single e1 d1).trans r', ?_, regs', mem', env'⟩
      rw [skipLabels, dif_pos h, if_pos hl]; exact pc'
    | _ => simp [isLabelOp, hop] at hl
  | case2 k h hl =>
    intro m hpc
    exact ⟨m, by simpa using Run.refl _, by rw [skipLabels, dif_pos h, if_neg hl, hpc], rfl, rfl, rfl⟩
  | case3 k h =>
    intro m hpc
    exact ⟨m, by simpa using Run.refl _, by rw [skipLabels, dif_neg h, hpc], rfl, rfl, rfl⟩

/-- The edge ops run as local steps with no events and change only the op. -/
theorem edge_run {tbl : AbiTable W} {runtime : Runtime W} {ops : List mach.MachOp} {m : MState}
    (pok : ProgOk prog) (running : s.outcome = .running) (hops : prog.funcs[s.func]? = some ops) {kt : Nat}
    (edge : EdgeOps ops m.pc kt) :
    ∃ m', Run arch abi prog tbl runtime { s with m := m } [] { s with m := m' } ∧
      m'.pc = kt ∧ m'.regs = m.regs ∧ m'.mem = m.mem ∧ m'.env = m.env := by
  rcases edge with rfl | ⟨_, _, rfl⟩ | ⟨l, q, l', hj, hq, hl', hkt⟩
  · exact ⟨m, by simpa using Run.refl _, rfl, rfl, rfl, rfl⟩
  · exact skipLabels_run (arch := arch) (abi := abi) (tbl := tbl) (runtime := runtime)
      pok running hops m.pc m rfl
  · have e1 : MachEvStep arch abi prog tbl runtime { s with m := m } [] { s with m := m.goto q } :=
      .localOp running hops (.jmp hj hq) (.of_mem rfl)
    have d1 : Det arch abi prog tbl runtime { s with m := m } [] { s with m := m.goto q } :=
      step_local' (s := { s with m := m }) pok running hops (.jmp hj hq)
        (wkAt_ops (s := { s with m := m }) hops hj (by simp [Quiet]))
    rcases hkt with rfl | rfl
    · have e2 : MachEvStep arch abi prog tbl runtime { s with m := m.goto q } []
          { s with m := (m.goto q).adv } :=
        .localOp running hops (.label hl') (.of_mem rfl)
      have d2 : Det arch abi prog tbl runtime { s with m := m.goto q } []
          { s with m := (m.goto q).adv } :=
        step_local' (s := { s with m := m.goto q }) pok running hops (.label hl')
          (wkAt_ops (s := { s with m := m.goto q }) hops hl' (by simp [Quiet]))
      exact ⟨(m.goto q).adv, by simpa using Run.step e1 d1 (Run.single e2 d2), rfl, rfl, rfl, rfl⟩
    · obtain ⟨m', r2, pc2, regs2, mem2, env2⟩ :=
        skipLabels_run (arch := arch) (abi := abi) (tbl := tbl) (runtime := runtime)
          pok running hops q (m.goto q) rfl
      exact ⟨m', by simpa using (Run.single e1 d1).trans r2, pc2, regs2, mem2, env2⟩

/-- A run between two different states starts with a step. -/
theorem Run.first_step {tbl : AbiTable W} {runtime : Runtime W} {s s' : MachEv.State W}
    (run : Run arch abi prog tbl runtime s [] s') (ne : s' ≠ s) :
    ∃ s₁, MachEvStep arch abi prog tbl runtime s [] s₁ ∧ Det arch abi prog tbl runtime s [] s₁ ∧
      Run arch abi prog tbl runtime s₁ [] s' := by
  generalize htr : ([] : Trace) = tr at run
  cases run with
  | refl => exact absurd rfl ne
  | step e d rest =>
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp htr.symm
    subst h1 h2
    exact ⟨_, e, d, rest⟩

theorem state_m_ne {s : MachEv.State W} {m : MState} (h : m.pc ≠ s.m.pc) :
    ({ s with m := m } : MachEv.State W) ≠ s := by
  intro e
  exact h (congrArg (fun u : MachEv.State W => u.m.pc) e)

/-- **The Mach side of a jump**: the moves and the edge ops to the target's boundary, with the
words the moves give; an empty instance does not move, a nonempty one starts with a step. -/
theorem jump_mach {tbl : AbiTable W} {runtime : Runtime W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (rel : MachRel arch abi prog cert runtime bootSp s t) {ops moves : List mach.MachOp} {kt : Nat}
    (hops : prog.funcs[s.func]? = some ops)
    (laid : ∀ i (h : i < moves.length), ops[s.m.pc + i]? = some moves[i])
    (movesOk : MovesOk arch abi prog s.func moves)
    (edgeOps : EdgeOps ops (s.m.pc + moves.length) kt) {empty : Bool}
    (hE : empty = true → moves = [] ∧ kt = s.m.pc)
    (hN : empty = false → moves ≠ [] ∨ kt ≠ s.m.pc + moves.length ∨
      JmpEdge ops (s.m.pc + moves.length) kt) :
    ∃ m2, (empty = true → m2 = s.m) ∧
      (empty = false → ∃ s₁, MachEvStep arch abi prog tbl runtime s [] s₁ ∧
        Det arch abi prog tbl runtime s [] s₁ ∧
        Run arch abi prog tbl runtime s₁ [] { s with m := m2 }) ∧
      m2.pc = kt ∧ (∀ r ∈ pinned arch, m2.regs r = s.m.regs r) ∧
      heapView arch prog { s with m := m2 } = heapView arch prog s ∧
      (∀ a, Untouched arch abi prog s a → m2.mem.read64 a = s.m.mem.read64 a) ∧
      m2.env = s.m.env ∧
      ∀ l, SrcOk arch abi prog s.func l → movesSrc arch moves l ≠ .none →
        srcWord arch m2 l = srcWord arch s.m (movesSrc arch moves l) := by
  cases empty with
  | true =>
    obtain ⟨rfl, hkt⟩ := hE rfl
    refine ⟨s.m, fun _ => rfl, (fun h => nomatch h), hkt.symm, fun _ _ => rfl, rfl,
      fun _ _ => rfl, rfl, fun l _ _ => rfl⟩
  | false =>
    have viaRuns : (moves ≠ [] ∨ kt ≠ s.m.pc + moves.length) → ∃ m2,
        (∃ s₁, MachEvStep arch abi prog tbl runtime s [] s₁ ∧
          Det arch abi prog tbl runtime s [] s₁ ∧
          Run arch abi prog tbl runtime s₁ [] { s with m := m2 }) ∧
        m2.pc = kt ∧ (∀ r ∈ pinned arch, m2.regs r = s.m.regs r) ∧
        heapView arch prog { s with m := m2 } = heapView arch prog s ∧
        (∀ a, Untouched arch abi prog s a → m2.mem.read64 a = s.m.mem.read64 a) ∧
        m2.env = s.m.env ∧
        ∀ l, SrcOk arch abi prog s.func l → movesSrc arch moves l ≠ .none →
          srcWord arch m2 l = srcWord arch s.m (movesSrc arch moves l) := by
      intro which
      obtain ⟨m1, run1, pc1, env1, keep1, view1, untouched1, words1⟩ :=
        moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok moves s rel.running hops
          laid movesOk (machRel_moveEnv rel)
      rw [← pc1] at edgeOps
      obtain ⟨m2, run2, pc2, regs2, mem2, env2⟩ :=
        edge_run (arch := arch) (abi := abi) (tbl := tbl) (runtime := runtime) pok rel.running hops
          edgeOps
      have run : Run arch abi prog tbl runtime s [] { s with m := m2 } := by
        simpa only [List.nil_append] using run1.trans run2
      have first : ∃ s₁, MachEvStep arch abi prog tbl runtime s [] s₁ ∧
          Det arch abi prog tbl runtime s [] s₁ ∧
          Run arch abi prog tbl runtime s₁ [] { s with m := m2 } := by
        rcases which with hm | hk
        · have ne : m1.pc ≠ s.m.pc := by
            rw [pc1]; cases moves with
            | nil => exact absurd rfl hm
            | cons _ _ => simp
          obtain ⟨s₁, e, d, rest⟩ := Run.first_step run1 (state_m_ne ne)
          exact ⟨s₁, e, d, by simpa only [List.nil_append] using rest.trans run2⟩
        · by_cases hm : moves = []
          · subst hm
            have ne : m2.pc ≠ s.m.pc := by rw [pc2]; simpa using hk
            exact Run.first_step run (state_m_ne ne)
          · have ne : m1.pc ≠ s.m.pc := by
              rw [pc1]; cases moves with
              | nil => exact absurd rfl hm
              | cons _ _ => simp
            obtain ⟨s₁, e, d, rest⟩ := Run.first_step run1 (state_m_ne ne)
            exact ⟨s₁, e, d, by simpa only [List.nil_append] using rest.trans run2⟩
      refine ⟨m2, first, pc2, fun r hr => by rw [regs2]; exact keep1 r hr,
        by rw [show heapView arch prog { s with m := m2 } = heapView arch prog { s with m := m1 } from
          heapView_eq rfl (congrFun regs2 _) mem2]; exact view1,
        fun a ha => by rw [mem2]; exact untouched1 a ha, by rw [env2]; exact env1,
        fun l lok nn => ?_⟩
      have : srcWord arch m2 l = srcWord arch m1 l := by cases l <;> simp [srcWord, regs2, mem2]
      rw [this]; exact words1 l lok nn
    rcases hN rfl with hm | hk | jmp
    · obtain ⟨m2, first, rest⟩ := viaRuns (.inl hm)
      exact ⟨m2, (fun h => nomatch h), fun _ => first, rest⟩
    · obtain ⟨m2, first, rest⟩ := viaRuns (.inr hk)
      exact ⟨m2, (fun h => nomatch h), fun _ => first, rest⟩
    · by_cases hm : moves = []
      · subst hm
        obtain ⟨l, q, _, hj, hq, _, rfl⟩ := jmp
        simp only [List.length_nil, Nat.add_zero] at hj
        have e1 : MachEvStep arch abi prog tbl runtime s [] { s with m := s.m.goto q } :=
          .localOp rel.running hops (.jmp hj hq) (.of_mem rfl)
        have d1 : Det arch abi prog tbl runtime s [] { s with m := s.m.goto q } :=
          step_local' (s := s) pok rel.running hops (.jmp hj hq) (wkAt_ops (s := s) hops hj (by simp [Quiet]))
        obtain ⟨m2, r2, pc2, regs2, mem2, env2⟩ :=
          skipLabels_run (arch := arch) (abi := abi) (tbl := tbl) (runtime := runtime)
            pok rel.running hops q (s.m.goto q) rfl
        refine ⟨m2, (fun h => nomatch h), fun _ => ⟨_, e1, d1, r2⟩, pc2,
          fun _ _ => by rw [regs2]; rfl,
          heapView_eq rfl (congrFun regs2 _) mem2,
          fun _ _ => by rw [mem2]; rfl, env2, fun l _ _ => ?_⟩
        cases l <;> simp [srcWord, regs2, mem2] <;> rfl
      · obtain ⟨m2, first, rest⟩ := viaRuns (.inl hm)
        exact ⟨m2, (fun h => nomatch h), fun _ => first, rest⟩

/-- **An edge taken.** The source writes the target's parameters from the arguments, read together,
and steps to the target's first row; a Mach state at the target's boundary that kept what
`machRel_after` asks and holds every value located there in its source's word is related to it. -/
theorem edge_rel (runtime : Runtime W)
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (fits : prog.FrameFits arch)
    (rel : MachRel arch abi prog cert runtime bootSp s t)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = [])
    {params args : List ssa.ValId} {tpc : Nat}
    (paramsNodup : params.Nodup) (sameLen : params.length = args.length)
    (typedEdge : List.Forall₂ (fun a p => ∃ ty, SsaSym.TyIs fc.fn a ty ∧ SsaSym.TyIs fc.fn p ty)
      args params)
    (defined : ∀ a ∈ args, ∃ v, (operand fc.entry a).read t.frame.regs = some v) {m2 : MState}
    (hkt : fc.opAt tpc = some m2.pc) (keep2 : ∀ r ∈ pinned arch, m2.regs r = s.m.regs r)
    (view2 : heapView arch prog { s with m := m2 } = heapView arch prog s)
    (untouched2 : ∀ a, Untouched arch abi prog s a → m2.mem.read64 a = s.m.mem.read64 a)
    (env2 : m2.env = s.m.env)
    (locs : ∀ id l', fc.loc tpc id = some l' → ∃ l,
      vlocWord arch { s with m := m2 } l' = vlocWord arch s l ∧
        ((id ∉ params ∧ fc.loc t.frame.point.pc id = some l) ∨
          (∃ (j : Nat) (a : ssa.ValId), params[j]? = some id ∧ args[j]? = some a ∧
            fc.loc t.frame.point.pc a = some l))) :
    ∃ tr t', execEdge runtime t
        ⟨tpc, (params.zip args).map (fun q => (slot fc.entry q.1, operand fc.entry q.2))⟩ =
          .next tr t' ∧ eraseInternalEvents tr = [] ∧
      t'.frame.point = { t.frame.point with pc := tpc } ∧ t'.stack = t.stack ∧
      MachRel arch abi prog cert runtime bootSp { s with m := m2 } t' := by
  obtain ⟨fc', hfc', -, -, -, vals, typed⟩ := rel.here
  have efc : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  subst fc'
  -- The source step.
  set qs := (params.zip args).map (fun q => (slot fc.entry q.1, operand fc.entry q.2)) with hqs
  have qsDefined : ∀ q ∈ qs, ∃ v, q.2.read t.frame.regs = some v := by
    intro q hq
    rw [hqs] at hq
    obtain ⟨⟨p, a⟩, hpa, rfl⟩ := List.mem_map.mp hq
    exact defined a (List.of_mem_zip hpa).2
  obtain ⟨pairs, related, hedge⟩ := execEdge_spec runtime t ⟨tpc, qs⟩ qsDefined
  replace related : List.Forall₂ (fun (q : Nat × Operand) (p : Nat × FullVal) =>
      p.1 = q.1 ∧ q.2.read t.frame.regs = some p.2) qs pairs := related
  set regs' := pairs.foldl (fun (r : RegFile) (p : Nat × FullVal) => r.write p.1 p.2)
    t.frame.regs with hregs'
  obtain ⟨tr, t', hjump, htr, hpoint, hregs, hhand, hcaught, hstack, hworld, hmail⟩ :=
    jump_spec runtime (t.withRegs regs') tpc
  have step : execEdge runtime t ⟨tpc, qs⟩ = .next tr t' := by rw [← hjump]; exact hedge
  -- What the step does to the registers.
  have hw : ∀ (r : RegFile) (p : Nat × FullVal),
      (fun (r : RegFile) (p : Nat × FullVal) => r.write p.1 p.2) r p = r.write p.1 p.2 :=
    fun _ _ => rfl
  have pairsFst : pairs.map Prod.fst = params.map (slot fc.entry) := by
    have rel1 : List.Forall₂ (fun (q : Nat × Operand) (p : Nat × FullVal) => p.1 = q.1) qs pairs :=
      related.imp (fun _ _ h => h.1)
    have e : List.map Prod.fst pairs = List.map Prod.fst qs := map_fst_of_forall₂ rel1
    rw [e, hqs, List.map_map]
    rw [show (Prod.fst ∘ fun (q : ssa.ValId × ssa.ValId) => (slot fc.entry q.1, operand fc.entry q.2)) =
        (slot fc.entry ∘ Prod.fst) from funext fun _ => rfl, ← List.map_map,
      List.map_fst_zip (by omega)]
  have slotsNodup : (pairs.map Prod.fst).Nodup := by
    rw [pairsFst]
    exact paramsNodup.map (slot_injective fc.entry)
  have regsOut : ∀ id, id ∉ params → (operand fc.entry id).read regs' =
      (operand fc.entry id).read t.frame.regs := by
    intro id notParam
    show regs' (slot fc.entry id) = t.frame.regs (slot fc.entry id)
    apply foldl_write_out _ hw
    intro p hp e
    have : p.1 ∈ pairs.map Prod.fst := List.mem_map_of_mem hp
    rw [pairsFst, e] at this
    obtain ⟨id', hid', same⟩ := List.mem_map.mp this
    exact notParam (slot_injective fc.entry same ▸ hid')
  have regsIn : ∀ (j : Nat) (id a : ssa.ValId), params[j]? = some id → args[j]? = some a →
      (operand fc.entry id).read regs' = (operand fc.entry a).read t.frame.regs := by
    intro j id a hid ha
    have hz : (params.zip args)[j]? = some (id, a) := List.getElem?_zip_eq_some.mpr ⟨hid, ha⟩
    have hq : qs[j]? = some (slot fc.entry id, operand fc.entry a) := by
      rw [hqs, List.getElem?_map, hz]
      rfl
    have hjq : j < qs.length := (List.getElem?_eq_some_iff.mp hq).1
    have hjp : j < pairs.length := related.length_eq ▸ hjq
    have hrel := List.forall₂_iff_get.mp related
    have qeq : qs[j] = (slot fc.entry id, operand fc.entry a) :=
      (List.getElem?_eq_some_iff.mp hq).2
    obtain ⟨h1, h2⟩ := hrel.2 j hjq hjp
    simp only [List.get_eq_getElem] at h1 h2
    rw [qeq] at h1 h2
    dsimp only at h1 h2
    show regs' (slot fc.entry id) = _
    rw [← h1, hregs', foldl_write_in _ hw pairs t.frame.regs slotsNodup _ (List.getElem_mem hjp)]
    exact h2.symm
  refine ⟨tr, t', step, htr, by rw [hpoint]; rfl, hstack, ?_⟩
  apply machRel_after archOk abiOk fits rel top hfc keep2 untouched2 view2 env2
    (by rw [hpoint]; rfl) hstack hhand hcaught hworld hmail
  · rw [hpoint]; exact hkt
  · -- Values at the target.
    rw [hregs, hpoint]
    intro id x l' read hl'
    obtain ⟨l, word, cases⟩ := locs id l' hl'
    rw [word]
    rcases cases with ⟨notParam, hl⟩ | ⟨j, a, hid, ha, hl⟩
    · have read0 : (operand fc.entry id).read t.frame.regs = some x := by
        rw [← regsOut id notParam]; exact read
      exact vals id x l read0 hl
    · have read0 : (operand fc.entry a).read t.frame.regs = some x := by
        rw [← regsIn j id a hid ha]; exact read
      obtain ⟨ty, hty, lane⟩ := vals a x l read0 hl
      obtain ⟨hja, e1⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨hjp, e2⟩ := List.getElem?_eq_some_iff.mp hid
      obtain ⟨ty', hta, htp⟩ := (List.forall₂_iff_get.mp typedEdge).2 j hja hjp
      simp only [List.get_eq_getElem] at hta htp
      rw [e1] at hta
      rw [e2] at htp
      obtain rfl : ty' = ty :=
        Option.some.inj ((show _ = _ from hta).symm.trans (show _ = _ from hty))
      exact ⟨ty', htp, lane⟩
  · -- Typing at the target.
    rw [hregs]
    intro id x read
    by_cases isParam : id ∈ params
    · obtain ⟨j, hj, e2⟩ := List.getElem_of_mem isParam
      have hid : params[j]? = some id := List.getElem?_eq_some_iff.mpr ⟨hj, e2⟩
      have hja : j < args.length := by omega
      have ha : args[j]? = some args[j] := List.getElem?_eq_getElem hja
      have read0 : (operand fc.entry args[j]).read t.frame.regs = some x := by
        rw [← regsIn j id args[j] hid ha]; exact read
      obtain ⟨ty, hty, repr⟩ := typed _ x read0
      obtain ⟨ty', hta, htp⟩ := (List.forall₂_iff_get.mp typedEdge).2 j hja hj
      simp only [List.get_eq_getElem] at hta htp
      rw [e2] at htp
      obtain rfl : ty' = ty :=
        Option.some.inj ((show _ = _ from hta).symm.trans (show _ = _ from hty))
      exact ⟨ty', htp, repr⟩
    · change (operand fc.entry id).read regs' = some x at read
      rw [regsOut id isParam] at read
      exact typed id x read

/-- **`jump`.** The source steps with no language-level events to the target block's first row,
whose parameters hold the arguments; the Mach state runs the template without events to the
target's boundary, and `MachRel` holds there. -/
theorem jump_top (runtime : Runtime W) (code : Program) {tbl : AbiTable W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert runtime bootSp s t)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = [])
    {params args : List ssa.ValId} {tpc : Nat}
    {empty : Bool} (ok : JumpRowOk arch abi prog s.func fc t.frame.point.pc params args tpc empty)
    (paramsNodup : params.Nodup) (sameLen : params.length = args.length)
    (typedEdge : List.Forall₂ (fun a p => ∃ ty, SsaSym.TyIs fc.fn a ty ∧ SsaSym.TyIs fc.fn p ty)
      args params)
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.condBr (.constant (.bool true))
        ⟨tpc, (params.zip args).map (fun q => (slot fc.entry q.1, operand fc.entry q.2))⟩
        ⟨tpc, (params.zip args).map (fun q => (slot fc.entry q.1, operand fc.entry q.2))⟩)))
    (defined : ∀ a ∈ args, ∃ v, (operand fc.entry a).read t.frame.regs = some v) :
    ∃ tr t', FullSsa.step runtime code t = .next tr t' ∧ eraseInternalEvents tr = [] ∧
      t'.frame.point = { t.frame.point with pc := tpc } ∧ t'.stack = t.stack ∧
      ∃ s', (empty = true → s' = s) ∧
        (empty = false → ∃ s₁, MachEvStep arch abi prog tbl runtime s [] s₁ ∧
          Det arch abi prog tbl runtime s [] s₁ ∧ Run arch abi prog tbl runtime s₁ [] s') ∧
        MachRel arch abi prog cert runtime bootSp s' t' := by
  obtain ⟨ops, k, moves, kt, hops, hk, laid, movesOk, edgeOps, hkt, hE, hN, locs⟩ := ok.ops
  obtain ⟨fc', hfc', -, hop, -, -, -⟩ := rel.here
  have efc : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  subst fc'
  obtain rfl : k = s.m.pc := Option.some.inj (hk.symm.trans hop)
  -- The Mach side.
  obtain ⟨m2, hEm, hNe, pc2, keep2, view2, untouched2, env2, words2⟩ :=
    jump_mach (tbl := tbl) (runtime := runtime) archOk abiOk hv pok rel hops laid movesOk edgeOps
      hE hN
  -- The source step.
  obtain ⟨tr, t', hedge, htr, hpoint, hstack, rel'⟩ :=
    edge_rel runtime archOk abiOk fits rel hfc top paramsNodup sameLen typedEdge defined
      (tpc := tpc) (by rw [pc2]; exact hkt) keep2 view2 untouched2 env2 (fun id l' hl' => by
        obtain ⟨l, srcOk, hsrc, cases⟩ := locs id l' hl'
        refine ⟨l, ?_, cases⟩
        rw [← srcWord_ofVLoc, ← srcWord_ofVLoc]
        show srcWord arch m2 _ = _
        rw [words2 _ srcOk (by rw [hsrc]; exact ofVLoc_ne_none l), hsrc])
  have step : FullSsa.step runtime code t = .next tr t' := by
    rw [← hedge]
    simp only [FullSsa.step, State.currentModule, row, exec, execTerm, Operand.read, if_true]
  exact ⟨tr, t', step, htr, hpoint, hstack, { s with m := m2 }, fun h => by rw [hEm h], hNe, rel'⟩

end BeamcProofs.Sim.F0

/-
# F0 templates: `switch`

Table entry `switch: Moves; Arms; Moves; Edge` (`table.rs`, `Form::Switch`): the exact `Switch` of
a term, selected as the chain of comparisons of its keys in the source's order. Each comparison is
`CmpRI key, word; Jcc Eq, arm` (or `Jcc Ne, next`), and the end of the chain is the default edge.

The lowered row of `Switch val Exact cases default` takes the edge `selectDestination` chooses: the
first case whose key is exactly equal (`=:=`) to the selector, else the default
(`exec_lowerSelect`). A key is a small integer or an atom, an immediate, so the selector's word
decides exact equality with it (`imm_exactEq_iff`).

**Certificate** (`SwitchRowOk`): the moves before the chain, the register that holds the selector
after them, and the chain (`ChainOk`): per case the word of its key, the comparison with its two
continuations (`CmpAt`), and the edge on the equal side (`ArmOk`), then the default's edge. An
edge's moves run after the row's own, so its sources are read back through both runs.

**Lemma** (`switch_top`): the source steps with no language-level events to the first row of the
chosen target, the Mach state runs the chain without events, and `MachRel` holds there.

`SwitchKind::TupleArity` has no row here: `check_row` refuses it.
-/
import BeamcProofs.Sim.F0.HopRows
import BeamcProofs.Sim.ReprRules.TermCmp
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtSelect

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot blockPc edge Link termBlockExt
  switchKey selectKind lowerSelect exec_lowerSelect)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open MachEv MachRel
open BeamcProofs.Sim.ReprRules (imm_exactEq_iff fullRepr_tag reprTag)

variable {W : Type}
variable {runtime : Runtime W}

/-! ## Keys -/

/-- `w` is the word of a switch key: an integer key is a small integer. -/
def KeyWord : ssa.SwitchKey → BitVec 64 → Prop
  | .Small n, w => IsFixnum n.val ∧ w = BitVec.ofNat 64 (encodeSmall n.val).toNat
  | .Atom a, w => w = BitVec.ofNat 64 (encodeAtom a.val).toNat

theorem keyWord_repr {k : ssa.SwitchKey} {w : BitVec 64} (h : KeyWord k w) (view : HeapView) :
    FullRepr view w (switchKey k) := by
  cases k with
  | Small n => obtain ⟨hn, rfl⟩ := h; exact fullRepr_small hn
  | Atom a =>
    obtain rfl : w = _ := h
    exact fullRepr_atom (by have := a.hBounds; scalar_tac)

/-- The selector's word is the key's word iff the selector is exactly equal to the key. -/
theorem keyWord_iff {k : ssa.SwitchKey} {w x : BitVec 64} (h : KeyWord k w) {view : HeapView}
    {v : FullVal} (r : FullRepr view x v) : v.exactEq (switchKey k) = true ↔ x = w := by
  have rk := keyWord_repr h view
  refine imm_exactEq_iff r rk (.inr ?_)
  rw [fullRepr_tag rk]
  cases k with
  | Small n =>
    have hn : fixMin ≤ n.val ∧ n.val ≤ fixMax := h.1
    simp [switchKey, reprTag, hn]
  | Atom a => simp [switchKey, reprTag]

/-! ## The certificate -/

/-- The comparison of register `key` with `w` at op `p` and its branch: control continues at `eq`
when they are equal and at `ne` when they differ. -/
def CmpAt (ops : List mach.MachOp) (p key : Nat) (w : BitVec 64) (eq ne : Nat) : Prop :=
  ∃ (a : Std.U8) (imm : Std.I32) (c : mach.Cond) (l : Std.U32) (q : Nat) (l' : Std.U32),
    ops[p]? = some (.CmpRI a imm) ∧ a.val = key ∧ IsGpr a ∧ imm.bv.signExtend 64 = w ∧
    ops[p + 1]? = some (.Jcc c l) ∧ LabelAt ops l q ∧ ops[q]? = some (.Label l') ∧
    ((c = .Eq ∧ eq = q + 1 ∧ ne = p + 2) ∨ (c = .Ne ∧ eq = p + 2 ∧ ne = q + 1))

/-- The ops from `s` are the edge from row `pc` to block `target` with `args`: moves and `EdgeOps`,
entered after the row's moves `pre`. Every value located at the target has its source before `pre`:
a parameter's argument, or the value itself. -/
def ArmOk (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) (fc : FuncCert) (pc : Nat)
    (ops pre : List mach.MachOp) (s : Nat) (target : ssa.BlockId) (args : List ssa.ValId) : Prop :=
  ∃ (b : ssa.SsaBlock) (moves : List mach.MachOp) (kt : Nat),
    fc.fn.blocks.val[target.val]? = some b ∧ b.params.val.Nodup ∧
    List.Forall₂ (fun a p => ∃ ty, SsaSym.TyIs fc.fn a ty ∧ SsaSym.TyIs fc.fn p ty)
      args b.params.val ∧
    (∀ i (h : i < moves.length), ops[s + i]? = some moves[i]) ∧ MovesOk arch abi prog g moves ∧
    EdgeOps ops (s + moves.length) kt ∧ fc.opAt (blockPc fc.fn fc.base target.val) = some kt ∧
    ∀ id l', fc.loc (blockPc fc.fn fc.base target.val) id = some l' → ∃ l,
      SrcOk arch abi prog g (Src.ofVLoc l') ∧
      SrcOk arch abi prog g (movesSrc arch moves (Src.ofVLoc l')) ∧
      movesSrc arch pre (movesSrc arch moves (Src.ofVLoc l')) = Src.ofVLoc l ∧
      ((id ∉ b.params.val ∧ fc.loc pc id = some l) ∨
        (∃ (j : Nat) (a : ssa.ValId), b.params.val[j]? = some id ∧ args[j]? = some a ∧
          fc.loc pc a = some l))

/-- The chain from op `p`: per case the comparison with its key's word, whose equal side is the
case's edge (`Arm`), and at the end the default's edge. -/
def ChainOk (ops : List mach.MachOp) (key : Nat) (Arm : Nat → ssa.BlockId → List ssa.ValId → Prop)
    (d : ssa.BlockId) (da : List ssa.ValId) : List ssa.SwitchCase → Nat → Prop
  | [], p => Arm p d da
  | c :: cs, p => ∃ w eq ne, KeyWord c.key w ∧ CmpAt ops p key w eq ne ∧
      Arm eq c.target c.args.val ∧ ChainOk ops key Arm d da cs ne

/-- **The certificate of a `Switch val Exact cases d da` row** at `pc` of function `g`
(`cert.rs` `switch_row`; table entry `Form::Switch`). -/
structure SwitchRowOk (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) (fc : FuncCert) (pc : Nat)
    (val : ssa.ValId) (cases : List ssa.SwitchCase) (d : ssa.BlockId) (da : List ssa.ValId) :
    Prop where
  ops : ∃ (ops : List mach.MachOp) (k : Nat) (pre : List mach.MachOp) (key : Nat),
    prog.funcs[g]? = some ops ∧ fc.opAt pc = some k ∧
    (∀ i (h : i < pre.length), ops[k + i]? = some pre[i]) ∧ MovesOk arch abi prog g pre ∧
    (∃ l, fc.loc pc val = some l ∧ movesSrc arch pre (.reg key) = Src.ofVLoc l) ∧
    SsaSym.TyIs fc.fn val .Term ∧ cases ≠ [] ∧
    ChainOk ops key (ArmOk arch abi prog g fc pc ops pre) d da cases (k + pre.length)

/-- The first op of a nonempty chain. -/
theorem ChainOk.first {ops : List mach.MachOp} {key : Nat}
    {Arm : Nat → ssa.BlockId → List ssa.ValId → Prop} {d : ssa.BlockId} {da : List ssa.ValId}
    {cases : List ssa.SwitchCase} {p : Nat} (ne : cases ≠ [])
    (h : ChainOk ops key Arm d da cases p) : ∃ a imm, ops[p]? = some (.CmpRI a imm) := by
  cases cases with
  | nil => exact absurd rfl ne
  | cons c cs =>
    obtain ⟨_, _, _, -, ⟨a, imm, _, _, _, _, hop, -⟩, -⟩ := h
    exact ⟨a, imm, hop⟩

/-! ## The source side -/

/-- A chosen edge: the lowering of the chosen target and arguments. -/
def chosen (v : FullVal) (cases : List ssa.SwitchCase) (d : ssa.BlockId) (da : List ssa.ValId) :
    ssa.BlockId × List ssa.ValId :=
  selectDestination .exact v (cases.map fun c => (switchKey c.key, (c.target, c.args.val))) (d, da)

theorem chosen_nil (v : FullVal) (d : ssa.BlockId) (da : List ssa.ValId) :
    chosen v [] d da = (d, da) := rfl

theorem select_cons {α : Type} (v key : FullVal) (x : α) (cs : List (FullVal × α)) (d : α) :
    selectDestination .exact v ((key, x) :: cs) d =
      if v.exactEq key = true then x else selectDestination .exact v cs d := by
  cases h : v.exactEq key <;> simp [selectDestination, SelectKind.matches, h]

theorem chosen_cons (v : FullVal) (c : ssa.SwitchCase) (cs : List ssa.SwitchCase) (d : ssa.BlockId)
    (da : List ssa.ValId) : chosen v (c :: cs) d da =
      if v.exactEq (switchKey c.key) = true then (c.target, c.args.val) else chosen v cs d da := by
  simp only [chosen, List.map_cons]
  exact select_cons v (switchKey c.key) (c.target, c.args.val) _ (d, da)

/-- The lowered select chooses the lowered edge of the chosen target. -/
theorem select_lowered {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} (v : FullVal)
    {d : ssa.BlockId} {da : List ssa.ValId} {fallback : Edge}
    (hd : edge f base entry d da = some fallback) :
    ∀ (cases : List ssa.SwitchCase) {lowered : List (FullVal × Edge)},
      cases.mapM (fun c => (edge f base entry c.target c.args.val).map (switchKey c.key, ·)) =
        some lowered →
      edge f base entry (chosen v cases d da).1 (chosen v cases d da).2 =
        some (selectDestination .exact v lowered fallback)
  | [], lowered, h => by
    simp only [List.mapM_nil] at h
    cases h
    exact hd
  | c :: cs, lowered, h => by
    rw [List.mapM_cons] at h
    cases he : edge f base entry c.target c.args.val with
    | none => simp [he] at h
    | some e =>
      cases hr : cs.mapM (fun c => (edge f base entry c.target c.args.val).map
          (switchKey c.key, ·)) with
      | none => simp [he, hr] at h
      | some rest =>
        simp [he, hr] at h
        subst h
        rw [chosen_cons, select_cons]
        split
        · exact he
        · exact select_lowered v hd cs hr

/-- A lowered select whose selector is undefined is stuck. -/
theorem exec_lowerSelect_undefined {p : Program} {s : FullMachine.State W} {n : Nat}
    {cases : List (FullVal × Edge)} {fallback : Edge} {pc : Nat}
    (read : (Operand.param n).read s.frame.regs = none) :
    exec runtime p s (lowerSelect .exact (.param n) cases fallback pc) = .stuck := by
  unfold lowerSelect
  repeat' split
  all_goals first
    | contradiction
    | simp_all [exec, execPrim, execExt]

/-- **The source step of a safe `Switch` row**: the edge of the chosen target, whose arguments are
defined. -/
theorem switch_source {code : Program} {t : FullMachine.State W} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : Link} {val : ssa.ValId}
    {cases : alloc.vec.Vec ssa.SwitchCase} {d : ssa.BlockId} {da : alloc.vec.Vec ssa.ValId}
    {blk : FullSsa.Block}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? = some blk)
    (lowered : termBlockExt f base entry (.Switch val .Exact cases d da) link t.frame.point.pc =
      some blk)
    (safe : FullSsa.step runtime code t ≠ .stuck) :
    ∃ v, (operand entry val).read t.frame.regs = some v ∧ ∃ e,
      edge f base entry (chosen v cases.val d da.val).1 (chosen v cases.val d da.val).2 = some e ∧
      FullSsa.step runtime code t = execEdge runtime t e := by
  simp only [termBlockExt, Option.bind_eq_bind] at lowered
  obtain ⟨low, arms, h⟩ := Option.bind_eq_some_iff.mp lowered
  obtain ⟨fallback, otherwise, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  have hs : FullSsa.step runtime code t = exec runtime code t
      (lowerSelect .exact (operand entry val) low fallback t.frame.point.pc) := by
    simp only [FullSsa.step, State.currentModule, row, selectKind]
  cases hr : (operand entry val).read t.frame.regs with
  | none => exact absurd (hs.trans (exec_lowerSelect_undefined hr)) safe
  | some v =>
    exact ⟨v, rfl, _, select_lowered v otherwise cases.val arms,
      hs.trans (exec_lowerSelect runtime code t .exact _ low fallback v hr)⟩

theorem edge_shape {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {target : ssa.BlockId} {args : List ssa.ValId} {b : ssa.SsaBlock} {e : Edge}
    (hb : f.blocks.val[target.val]? = some b) (he : edge f base entry target args = some e) :
    b.params.val.length = args.length ∧
      e = ⟨blockPc f base target.val,
        (b.params.val.zip args).map (fun q => (slot entry q.1, operand entry q.2))⟩ := by
  simp [edge, hb] at he
  exact ⟨he.1, he.2.symm⟩

theorem zip_defined {regs : RegFile} {params args : List ssa.ValId} {entry : List ssa.ValId}
    (sameLen : params.length = args.length)
    (defined : ∀ q ∈ (params.zip args).map (fun q => (slot entry q.1, operand entry q.2)),
      ∃ v, q.2.read regs = some v) :
    ∀ a ∈ args, ∃ v, (operand entry a).read regs = some v := by
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hjp : j < params.length := by omega
  refine defined (slot entry params[j], operand entry args[j]) ?_
  apply List.mem_map.mpr
  refine ⟨(params[j], args[j]), ?_, rfl⟩
  exact List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩

/-! ## The machine side -/

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-- A local step of a quiet op that keeps the memory, as a run. -/
theorem quiet_run {tbl : AbiTable W} {ops : List mach.MachOp} {m m' : MState} {op : mach.MachOp}
    (pok : ProgOk prog) (running : s.outcome = .running) (hops : prog.funcs[s.func]? = some ops)
    (h : MachStep ops m m') (hop : ops[m.pc]? = some op) (q : Quiet op) (mem : m'.mem = m.mem) :
    Run arch abi prog tbl runtime { s with m := m } [] { s with m := m' } :=
  Run.single (.localOp running hops h (.of_mem mem))
    (step_local' (s := { s with m := m }) pok running hops h
      (wkAt_ops (s := { s with m := m }) hops hop q))

/-- **One comparison of the chain** runs to the side the words choose; only the flags and the op
change. Its first step is the comparison. -/
theorem cmp_run {tbl : AbiTable W} {ops : List mach.MachOp} {m : MState}
    (pok : ProgOk prog) (running : s.outcome = .running) (hops : prog.funcs[s.func]? = some ops)
    {key : Nat} {w : BitVec 64} {eq ne : Nat} (c : CmpAt ops m.pc key w eq ne) :
    ∃ mc m', Run arch abi prog tbl runtime { s with m := m } [] { s with m := mc } ∧
      mc.pc = m.pc + 1 ∧ Run arch abi prog tbl runtime { s with m := mc } [] { s with m := m' } ∧
      m'.pc = (if m.regs key = w then eq else ne) ∧ m'.regs = m.regs ∧ m'.mem = m.mem ∧
      m'.env = m.env := by
  obtain ⟨a, imm, c, l, q, l', hcmp, rfl, gpr, himm, hjcc, hq, hl', sides⟩ := c
  let mc : MState := (m.setFlags (some (m.regs a.val, imm.bv.signExtend 64))).adv
  have run1 : Run arch abi prog tbl runtime { s with m := m } [] { s with m := mc } :=
    quiet_run pok running hops (.cmpRI hcmp gpr) hcmp (by simp [Quiet]) rfl
  have hjcc' : ops[mc.pc]? = some (.Jcc c l) := hjcc
  -- the branch taken, to past its label
  have taken : mc.condition c = some true → ∃ m', Run arch abi prog tbl runtime
      { s with m := mc } [] { s with m := m' } ∧ m'.pc = q + 1 ∧ m'.regs = m.regs ∧
      m'.mem = m.mem ∧ m'.env = m.env := by
    intro cond
    have r1 : Run arch abi prog tbl runtime { s with m := mc } [] { s with m := mc.goto q } :=
      quiet_run pok running hops (.jccTaken hjcc' cond hq) hjcc' (by simp [Quiet]) rfl
    have r2 : Run arch abi prog tbl runtime { s with m := mc.goto q } []
        { s with m := (mc.goto q).adv } :=
      quiet_run pok running hops (.label hl') hl' (by simp [Quiet]) rfl
    exact ⟨(mc.goto q).adv, by simpa using r1.trans r2, rfl, rfl, rfl, rfl⟩
  have fell : mc.condition c = some false → ∃ m', Run arch abi prog tbl runtime
      { s with m := mc } [] { s with m := m' } ∧ m'.pc = m.pc + 2 ∧ m'.regs = m.regs ∧
      m'.mem = m.mem ∧ m'.env = m.env := fun cond =>
    ⟨mc.adv, quiet_run pok running hops (.jccNot hjcc' cond) hjcc' (by simp [Quiet]) rfl,
      rfl, rfl, rfl, rfl⟩
  rcases sides with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have cond : mc.condition .Eq = some (decide (m.regs a.val = w)) := by rw [← himm]; rfl
    by_cases same : m.regs a.val = w
    · obtain ⟨m', r, hpc, rest⟩ := taken (by rw [cond]; simp [same])
      exact ⟨mc, m', run1, rfl, r, by rw [ite_eq_left same]; exact hpc, rest⟩
    · obtain ⟨m', r, hpc, rest⟩ := fell (by rw [cond]; simp [same])
      exact ⟨mc, m', run1, rfl, r, by rw [ite_eq_right same]; exact hpc, rest⟩
  · have cond : mc.condition .Ne = some (decide (m.regs a.val ≠ w)) := by rw [← himm]; rfl
    by_cases same : m.regs a.val = w
    · obtain ⟨m', r, hpc, rest⟩ := fell (by rw [cond]; simp [same])
      exact ⟨mc, m', run1, rfl, r, by rw [ite_eq_left same]; exact hpc, rest⟩
    · obtain ⟨m', r, hpc, rest⟩ := taken (by rw [cond]; simp [same])
      exact ⟨mc, m', run1, rfl, r, by rw [ite_eq_right same]; exact hpc, rest⟩

/-- **The chain runs to the edge of the chosen target.** -/
theorem chain_run {tbl : AbiTable W} {ops : List mach.MachOp}
    (pok : ProgOk prog) (running : s.outcome = .running) (hops : prog.funcs[s.func]? = some ops)
    {view : HeapView} {key : Nat} {x : BitVec 64} {v : FullVal} (repr : FullRepr view x v)
    {Arm : Nat → ssa.BlockId → List ssa.ValId → Prop} {d : ssa.BlockId} {da : List ssa.ValId} :
    ∀ (cases : List ssa.SwitchCase) (m : MState), ChainOk ops key Arm d da cases m.pc →
      m.regs key = x → ∃ m', Run arch abi prog tbl runtime { s with m := m } [] { s with m := m' } ∧
        m'.regs = m.regs ∧ m'.mem = m.mem ∧ m'.env = m.env ∧
        Arm m'.pc (chosen v cases d da).1 (chosen v cases d da).2 ∧
        (cases ≠ [] → ∃ mc, Run arch abi prog tbl runtime { s with m := m } [] { s with m := mc } ∧
          mc.pc = m.pc + 1 ∧ Run arch abi prog tbl runtime { s with m := mc } [] { s with m := m' })
  | [], m, chain, _ => ⟨m, by simpa using Run.refl _, rfl, rfl, rfl, chain, fun h => absurd rfl h⟩
  | c :: cs, m, chain, hx => by
    obtain ⟨w, eq, ne, hw, cmp, arm, rest⟩ := chain
    obtain ⟨mc, m1, run0, pc0, run1, pc1, regs1, mem1, env1⟩ :=
      cmp_run (arch := arch) (abi := abi) (tbl := tbl) (runtime := runtime) pok running hops cmp
    have run : Run arch abi prog tbl runtime { s with m := m } [] { s with m := m1 } := by
      simpa using run0.trans run1
    rw [chosen_cons]
    by_cases hit : v.exactEq (switchKey c.key) = true
    · have same : m.regs key = w := by rw [hx]; exact (keyWord_iff hw repr).mp hit
      rw [ite_eq_left same] at pc1
      rw [ite_eq_left hit]
      exact ⟨m1, run, regs1, mem1, env1, by rw [pc1]; exact arm, fun _ => ⟨mc, run0, pc0, run1⟩⟩
    · have differ : m.regs key ≠ w := by
        rw [hx]; exact fun e => hit ((keyWord_iff hw repr).mpr e)
      rw [ite_eq_right differ] at pc1
      rw [ite_eq_right hit]
      obtain ⟨m2, run2, regs2, mem2, env2, arm2, -⟩ :=
        chain_run pok running hops repr cs m1 (by rw [pc1]; exact rest) (by rw [regs1]; exact hx)
      exact ⟨m2, by simpa using run.trans run2, regs2.trans regs1, mem2.trans mem1,
        env2.trans env1, arm2, fun _ => ⟨mc, run0, pc0, by simpa using run1.trans run2⟩⟩

/-! ## The template -/

/-- **The chosen edge, from the end of the comparisons** (`m2`, which changed no register or
memory after the row's moves, `m1`): the machine runs the edge's moves and ops to the target's first
row, the source takes the edge, and `MachRel` holds there. -/
theorem arm_top (runtime : Runtime W) {tbl : AbiTable W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert runtime bootSp s t)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = [])
    {ops pre : List mach.MachOp} (hops : prog.funcs[s.func]? = some ops) {m1 m2 : MState}
    (env1 : m1.env = s.m.env) (keep1 : ∀ r ∈ pinned arch, m1.regs r = s.m.regs r)
    (view1 : heapView arch prog { s with m := m1 } = heapView arch prog s)
    (untouched1 : ∀ a, Untouched arch abi prog s a → m1.mem.read64 a = s.m.mem.read64 a)
    (words1 : ∀ x, SrcOk arch abi prog s.func x → movesSrc arch pre x ≠ .none →
      srcWord arch m1 x = srcWord arch s.m (movesSrc arch pre x))
    (regs2 : m2.regs = m1.regs) (mem2 : m2.mem = m1.mem) (env2 : m2.env = m1.env)
    {target : ssa.BlockId} {args : List ssa.ValId}
    (arm : ArmOk arch abi prog s.func fc t.frame.point.pc ops pre m2.pc target args) {e : Edge}
    (hedge : edge fc.fn fc.base fc.entry target args = some e)
    (safe : execEdge runtime t e ≠ .stuck) :
    ∃ tr t' m4, execEdge runtime t e = .next tr t' ∧ eraseInternalEvents tr = [] ∧
      t'.stack = t.stack ∧
      Run arch abi prog tbl runtime { s with m := m2 } [] { s with m := m4 } ∧
      MachRel arch abi prog cert runtime bootSp { s with m := m4 } t' := by
  have env0 := machRel_moveEnv rel
  obtain ⟨b, moves, kt, hb, nodup, typedEdge, laid3, movesOk, edgeOps, hkt, locs⟩ := arm
  have spP : arch.spReg ∈ pinned arch := by simp [pinned]
  have ctxP : arch.ctxReg ∈ pinned arch := by simp [pinned]
  have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
  have keep2 : ∀ r ∈ pinned arch, m2.regs r = s.m.regs r := fun r hr => by
    rw [regs2]; exact keep1 r hr
  have env2' : MoveEnv arch abi prog ({ s with m := m2 } : MachEv.State W) _ :=
    env0.with (keep2 _ spP) (keep2 _ ctxP) (keep2 _ heapP) (by
      rw [mem2]
      exact untouched1 _ (untouched_ctx abiOk env0 (f := .xExtra) (fun _ h => by cases h)))
  obtain ⟨m3, run3, pc3, env3, keep3, view3, untouched3, words3⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok moves
      ({ s with m := m2 } : MachEv.State W) rel.running hops laid3 movesOk env2'
  rw [← show m3.pc = m2.pc + moves.length from pc3] at edgeOps
  obtain ⟨m4, run4, pc4, regs4, mem4, env4⟩ :=
    edge_run (s := s) (arch := arch) (abi := abi) (tbl := tbl) (runtime := runtime) pok
      rel.running hops edgeOps
  have view2 : heapView arch prog { s with m := m2 } = heapView arch prog s := by
    rw [show heapView arch prog { s with m := m2 } = heapView arch prog { s with m := m1 } from
      heapView_eq rfl (congrFun regs2 _) mem2]
    exact view1
  have view4 : heapView arch prog { s with m := m4 } = heapView arch prog s := by
    rw [show heapView arch prog { s with m := m4 } = heapView arch prog { s with m := m3 } from
      heapView_eq rfl (congrFun regs4 _) mem4]
    exact Eq.trans view3 view2
  have keep4 : ∀ r ∈ pinned arch, m4.regs r = s.m.regs r := fun r hr => by
    rw [regs4]; exact (keep3 r hr).trans (keep2 r hr)
  have untouched4 : ∀ a, Untouched arch abi prog s a → m4.mem.read64 a = s.m.mem.read64 a := by
    intro a ha
    have ha2 : Untouched arch abi prog ({ s with m := m2 } : MachEv.State W) a := by
      unfold Untouched at ha ⊢
      show _ ∧ (_ ≤ (m2.regs _).toNat ∨ (m2.regs _).toNat + _ ≤ _) ∧ _
      rw [keep2 _ spP]; exact ha
    rw [mem4, untouched3 a ha2]
    show m2.mem.read64 a = _
    rw [mem2]; exact untouched1 a ha
  -- The chosen edge.
  obtain ⟨sameLen, rfl⟩ := edge_shape hb hedge
  have defined := zip_defined sameLen (execEdge_defined safe)
  obtain ⟨tr, t', hexec, htr, -, hstack, rel'⟩ :=
    edge_rel runtime archOk abiOk fits rel hfc top nodup sameLen typedEdge defined (m2 := m4)
      (by rw [pc4]; exact hkt) keep4 view4 untouched4
      (by rw [env4, env3]; show m2.env = _; rw [env2, env1]) (fun id l' hl' => by
        obtain ⟨l, srcOk, srcOk', hsrc, origin⟩ := locs id l' hl'
        refine ⟨l, ?_, origin⟩
        have some' : movesSrc arch moves (Src.ofVLoc l') ≠ .none := by
          intro h
          rw [h, movesSrc_none] at hsrc
          exact ofVLoc_ne_none l hsrc.symm
        rw [← srcWord_ofVLoc, ← srcWord_ofVLoc]
        show srcWord arch m4 _ = _
        rw [show srcWord arch m4 (Src.ofVLoc l') = srcWord arch m3 (Src.ofVLoc l') by
            cases Src.ofVLoc l' <;> simp [srcWord, regs4, mem4],
          words3 _ srcOk some',
          show srcWord arch m2 (movesSrc arch moves (Src.ofVLoc l')) =
              srcWord arch m1 (movesSrc arch moves (Src.ofVLoc l')) by
            cases movesSrc arch moves (Src.ofVLoc l') <;> simp [srcWord, regs2, mem2],
          words1 _ srcOk' (by rw [hsrc]; exact ofVLoc_ne_none l), hsrc])
  exact ⟨tr, t', m4, hexec, htr, hstack, by simpa only [List.nil_append] using run3.trans run4,
    rel'⟩

/-- **`switch`.** The source steps with no language-level events to the first row of the target
that the selector chooses; the Mach state runs the moves, the comparisons and the edge's ops (a
first step, then the rest) to that row's boundary, and `MachRel` holds there. -/
theorem switch_top (runtime : Runtime W) (code : Program) {tbl : AbiTable W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert runtime bootSp s t)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = [])
    {val : ssa.ValId} {cases : alloc.vec.Vec ssa.SwitchCase} {d : ssa.BlockId}
    {da : alloc.vec.Vec ssa.ValId}
    (ok : SwitchRowOk arch abi prog s.func fc t.frame.point.pc val cases.val d da.val)
    {blk : FullSsa.Block} {link : Link}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? = some blk)
    (lowered : termBlockExt fc.fn fc.base fc.entry (.Switch val .Exact cases d da) link
      t.frame.point.pc = some blk)
    (safe : FullSsa.step runtime code t ≠ .stuck) :
    ∃ tr t', FullSsa.step runtime code t = .next tr t' ∧ eraseInternalEvents tr = [] ∧
      t'.stack = t.stack ∧
      ∃ s', (∃ s₁, MachEvStep arch abi prog tbl runtime s [] s₁ ∧
          Det arch abi prog tbl runtime s [] s₁ ∧ Run arch abi prog tbl runtime s₁ [] s') ∧
        MachRel arch abi prog cert runtime bootSp s' t' := by
  obtain ⟨ops, k, pre, key, hops, hk, laid, preOk, ⟨lv, hlv, hkey⟩, tyV, nonempty, chain⟩ := ok.ops
  obtain ⟨fc', hfc', -, hop, -, vals, -⟩ := rel.here
  have efc : fc' = fc := Option.some.inj (hfc'.symm.trans hfc)
  subst fc'
  obtain rfl : k = s.m.pc := Option.some.inj (hk.symm.trans hop)
  -- The source: the selector is defined, and the step is the chosen edge.
  obtain ⟨v, hread, e, hedge, step⟩ := switch_source row lowered safe
  -- The selector's word represents it.
  have reprV : FullRepr (heapView arch prog s) (vlocWord arch s lv) v := by
    obtain ⟨ty, hty, lane⟩ := vals val v lv hread hlv
    obtain rfl : ssa.ValType.Term = ty :=
      Option.some.inj ((show _ = _ from tyV).symm.trans (show _ = _ from hty))
    exact lane
  -- The machine: the row's moves, the chain, the edge's moves, the edge's ops.
  have env0 := machRel_moveEnv rel
  obtain ⟨m1, run1, pc1, env1, keep1, view1, untouched1, words1⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok pre s rel.running hops laid
      preOk env0
  have keyWord : m1.regs key = vlocWord arch s lv := by
    have := words1 (.reg key) trivial (by rw [hkey]; exact ofVLoc_ne_none lv)
    rw [hkey] at this
    rw [← srcWord_ofVLoc]
    exact this
  obtain ⟨m2, run2, regs2, mem2, env2, arm, first2⟩ :=
    chain_run (arch := arch) (abi := abi) (tbl := tbl) (runtime := runtime) (s := s) pok
      rel.running hops reprV cases.val m1 (by rw [pc1]; exact chain) keyWord
  obtain ⟨tr, t', m4, hexec, htr, hstack, run4, rel'⟩ :=
    arm_top (tbl := tbl) runtime archOk abiOk hv pok fits rel hfc top hops env1 keep1 view1
      untouched1 words1 regs2 mem2 env2 arm hedge (by rw [← step]; exact safe)
  -- A first step: the end of the row's moves or the first comparison is past the boundary.
  have start : ∃ s₁, MachEvStep arch abi prog tbl runtime s [] s₁ ∧
      Det arch abi prog tbl runtime s [] s₁ ∧
      Run arch abi prog tbl runtime s₁ [] { s with m := m4 } := by
    obtain ⟨mc, runc, pcc, runr⟩ := first2 nonempty
    have ne : mc.pc ≠ s.m.pc := by rw [pcc, pc1]; omega
    obtain ⟨s₁, e1, d1, r1⟩ := Run.first_step
      (by simpa only [List.nil_append] using run1.trans runc) (state_m_ne ne)
    refine ⟨s₁, e1, d1, ?_⟩
    simpa only [List.nil_append] using (r1.trans runr).trans run4
  exact ⟨tr, t', step.trans hexec, htr, hstack, { s with m := m4 }, start, rel'⟩

end BeamcProofs.Sim.F0

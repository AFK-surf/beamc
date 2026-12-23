/-
# F0 templates: `cmp_branch`

Table entry `cmp_branch: Moves; Arms; Moves; Edge` (`table.rs`, `Form::CmpBranch`): the comparison
`c = (x =:= k)` with an immediate `k`, the last instruction of its block, and the block's `Branch c`,
selected as one `CmpRI key, word; Jcc Eq, then` (or `Jcc Ne, else`). `c` is never in a register.

**Certificate** (`CmpRowOk`): the comparison's row has the boundary and the locations, `k` at an
immediate word and `c` at none; the `Branch`'s row has no boundary. The comparison with its two
continuations is `CmpAt` and each side is an edge as a `Switch`'s arm is (`ArmOk`).

**Lemma** (`cmp_top`): the source takes its two steps, the comparison and the branch, to the first row
of the chosen target; the Mach state runs the moves, the comparison and the edge, and `MachRel`
holds there. No boundary lies between the two source steps, so the state between them is related under
a certificate that gives the `Branch`'s row the comparison's boundary and locations (`FuncCert.fused`),
which agrees with the real one at every row that has a boundary.
-/
import BeamcProofs.Sim.F0.Switch
import BeamcProofs.Sim.F0.Silent
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtPrims

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot blockPc edge Link ExtCtx instrExt
  termBlockExt callEdge instr prim primExt termExt term)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open MachEv MachRel
open BeamcProofs.Sim.ReprRules (imm_exactEq_iff)

variable {W : Type} {runtime : Runtime W}

/-! ## The certificate -/

/-- **The certificate of `c = (x =:= k)` at row `pc` and the `Branch c yes ys no ns` after it**
(`cert.rs` `cmp_row`, `branch_row`; table entry `Form::CmpBranch`). -/
structure CmpRowOk (arch : Arch) (abi : Abi) (prog : Prog) (g : Nat) (fc : FuncCert) (pc : Nat)
    (c x k : ssa.ValId) (yes : ssa.BlockId) (ys : List ssa.ValId) (no : ssa.BlockId)
    (ns : List ssa.ValId) : Prop where
  typeC : SsaSym.TyIs fc.fn c .Bool
  typeX : SsaSym.TyIs fc.fn x .Term
  typeK : SsaSym.TyIs fc.fn k .Term
  /-- The comparison's result has no location, and the `Branch`'s row no boundary. -/
  noLoc : fc.loc pc c = none
  noOp : fc.opAt (pc + 1) = none
  ops : ∃ (ops : List mach.MachOp) (k0 : Nat) (pre : List mach.MachOp) (key : Nat) (w : BitVec 64)
      (eq ne : Nat),
    prog.funcs[g]? = some ops ∧ fc.opAt pc = some k0 ∧
    (∀ i (h : i < pre.length), ops[k0 + i]? = some pre[i]) ∧ MovesOk arch abi prog g pre ∧
    (∃ l, fc.loc pc x = some l ∧ movesSrc arch pre (.reg key) = Src.ofVLoc l) ∧
    fc.loc pc k = some (.imm w) ∧ w &&& 3#64 = 3#64 ∧
    CmpAt ops (k0 + pre.length) key w eq ne ∧
    ArmOk arch abi prog g fc pc ops pre eq yes ys ∧ ArmOk arch abi prog g fc pc ops pre ne no ns

/-! ## The source side -/

theorem lowered_cmp {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {resume : Option Edge} {dsts args : alloc.vec.Vec ssa.ValId} {c x k : ssa.ValId}
    {blk : FullSsa.Block} (hd : dsts.val = [c]) (ha : args.val = [x, k])
    (tyC : SsaSym.TyIs f c .Bool)
    (h : instrExt names f base entry (.Prim dsts (.Cmp .EqExact) args none) link resume = some blk) :
    blk = .ext (.primitive (.comparison names.names .eqExact) [operand entry x, operand entry k]
      [slot entry c] none) := by
  have tyC' : f.val_types.val[c.val]? = some .Bool := tyC
  simp [instrExt, callEdge, instr, prim, primExt, hd, ha, tyC',
    BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveWithOperands,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.boxResult,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.boxedFor,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.extProducesBool,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.extCmp,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive] at h
  exact h.symm

theorem lowered_branch {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {pc : Nat} {c : ssa.ValId} {yes no : ssa.BlockId} {ys ns : alloc.vec.Vec ssa.ValId}
    {blk : FullSsa.Block}
    (h : termBlockExt f base entry (.Branch c yes ys no ns) link pc = some blk) :
    ∃ ey en, edge f base entry yes ys.val = some ey ∧ edge f base entry no ns.val = some en ∧
      blk = .control (.condBr (operand entry c) ey en) := by
  cases hy : edge f base entry yes ys.val with
  | none => simp [termBlockExt, termExt, term, hy] at h
  | some ey =>
    cases hn : edge f base entry no ns.val with
    | none => simp [termBlockExt, termExt, term, hy, hn] at h
    | some en =>
      simp [termBlockExt, termExt, term, hy, hn] at h
      exact ⟨ey, en, rfl, rfl, h.symm⟩

/-- The comparison's source step: both operands are defined, and the answer is written. -/
theorem step_cmp {code : Program} {t : FullMachine.State W} {names : List String}
    {entry : List ssa.ValId} {c x k : ssa.ValId}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.ext (.primitive (.comparison names .eqExact) [operand entry x, operand entry k]
        [slot entry c] none)))
    (safe : FullSsa.step runtime code t ≠ .stuck) :
    ∃ vx vk, (operand entry x).read t.frame.regs = some vx ∧
      (operand entry k).read t.frame.regs = some vk ∧
      FullSsa.step runtime code t =
        .next [] (t.advance.withRegs (t.frame.regs.write (slot entry c) (.bool (vx.exactEq vk)))) := by
  have hs : FullSsa.step runtime code t = execExtPrimitive runtime t (.comparison names .eqExact)
      [operand entry x, operand entry k] [slot entry c] (fun next exc => next.raise exc) := by
    simp only [FullSsa.step, State.currentModule, row, exec, execExt]
  cases hx : (operand entry x).read t.frame.regs with
  | none => exact absurd (hs.trans (by simp [execExtPrimitive, hx])) safe
  | some vx =>
    cases hk : (operand entry k).read t.frame.regs with
    | none => exact absurd (hs.trans (by simp [execExtPrimitive, hx, hk])) safe
    | some vk =>
      refine ⟨vx, vk, rfl, rfl, hs.trans ?_⟩
      simp [execExtPrimitive, hx, hk, ExtPrim.eval, ExtCmp.result, bindResults]
      rfl

theorem step_branch {code : Program} {t : FullMachine.State W} {o : Operand} {b : Bool}
    {ey en : Edge}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.condBr o ey en)))
    (read : o.read t.frame.regs = some (.bool b)) :
    FullSsa.step runtime code t = execEdge runtime t (if b then ey else en) := by
  simp only [FullSsa.step, State.currentModule, row, exec, execTerm, read]

/-- An edge's step lands on its target. -/
theorem execEdge_pc {t t' : FullMachine.State W} {e : Edge} {tr : Trace}
    (h : execEdge runtime t e = .next tr t') : t'.frame.point.pc = e.target := by
  unfold execEdge at h
  split at h
  · cases h
  · rename_i pairs _
    obtain ⟨_, _, hj, -, hpoint, -⟩ := jump_spec runtime
      (t.withRegs (pairs.foldl (fun regs (dst, value) => regs.write dst value) t.frame.regs)) e.target
    have both := hj.symm.trans h
    cases both
    rw [hpoint]

/-! ## The state between the two source steps -/

/-- `fc` with row `pc`'s boundary and locations at row `pc + 1` too. -/
def _root_.BeamcProofs.Sim.MachRel.FuncCert.fused (fc : FuncCert) (pc : Nat) : FuncCert :=
  { fc with
    opAt := fun q => if q = pc + 1 then fc.opAt pc else fc.opAt q
    loc := fun q => if q = pc + 1 then fc.loc pc else fc.loc q }

/-- `cert` with function `g`'s certificate `fc`. -/
def _root_.BeamcProofs.Sim.MachRel.Cert.set (cert : Cert) (g : Nat) (fc : FuncCert) : Cert :=
  ⟨fun h => if h = g then some fc else cert.funcs h⟩

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-- With no caller frames, `MachRel` reads only the current function's certificate, and that only at
the current row. -/
theorem machRel_cert {cert' : Cert} {fc' : FuncCert}
    (rel : MachRel arch abi prog cert runtime bootSp s t) (top : s.frames = [])
    (hfc : cert.funcs s.func = some fc) (hfc' : cert'.funcs s.func = some fc')
    (fn : fc'.fn = fc.fn) (mod : fc'.modAtom = fc.modAtom) (entry : fc'.entry = fc.entry)
    (op : fc'.opAt t.frame.point.pc = fc.opAt t.frame.point.pc)
    (loc : fc'.loc t.frame.point.pc = fc.loc t.frame.point.pc) :
    MachRel arch abi prog cert' runtime bootSp s t := by
  obtain ⟨fc0, h0, hmod, hop, henv, vals, typed⟩ := rel.here
  obtain rfl : fc = fc0 := Option.some.inj (hfc.symm.trans h0)
  have frames : FramesRel arch abi prog cert' bootSp s 0 s.frames t.stack := by
    have h := rel.frames
    rw [top] at h ⊢
    cases ht : t.stack with
    | nil => trivial
    | cons _ _ => rw [ht] at h; exact h.elim
  exact { rel with
    here := ⟨fc', hfc', by rw [mod]; exact hmod, by rw [op]; exact hop, henv,
      by unfold ValsRel at vals ⊢; rw [entry, loc, fn]; exact vals, by rw [fn, entry]; exact typed⟩
    frames := frames }

/-- An edge of the row `pc` is one of `pc + 1` under the fused certificate. -/
theorem armOk_fused {g pc p : Nat} {ops pre : List mach.MachOp} {target : ssa.BlockId}
    {args : List ssa.ValId} (noOp : fc.opAt (pc + 1) = none)
    (arm : ArmOk arch abi prog g fc pc ops pre p target args) :
    ArmOk arch abi prog g (fc.fused pc) (pc + 1) ops pre p target args := by
  obtain ⟨b, moves, kt, hb, nodup, typed, laid, movesOk, edgeOps, hkt, locs⟩ := arm
  have ne : blockPc fc.fn fc.base target.val ≠ pc + 1 := fun e => by
    rw [e, noOp] at hkt; cases hkt
  refine ⟨b, moves, kt, hb, nodup, typed, laid, movesOk, edgeOps, ?_, ?_⟩
  · show (if blockPc fc.fn fc.base target.val = pc + 1 then _ else _) = _
    rw [if_neg ne]; exact hkt
  · intro id l' hl'
    have hl : fc.loc (blockPc fc.fn fc.base target.val) id = some l' := by
      have h : (if blockPc fc.fn fc.base target.val = pc + 1 then fc.loc pc
        else fc.loc (blockPc fc.fn fc.base target.val)) id = some l' := hl'
      rw [if_neg ne] at h; exact h
    obtain ⟨l, h1, h2, h3, h4⟩ := locs id l' hl
    refine ⟨l, h1, h2, h3, ?_⟩
    have here : (fc.fused pc).loc (pc + 1) = fc.loc pc := by simp [FuncCert.fused]
    rw [here]; exact h4

/-! ## The template -/

/-- **`cmp_branch`.** The source steps twice with no language-level events, past the comparison and
to the first row of the target its answer chooses; the Mach state runs the moves, the comparison and
the edge's ops (a first step, then the rest) to that row's boundary, and `MachRel` holds there. -/
theorem cmp_top (runtime : Runtime W) (code : Program) {tbl : AbiTable W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert runtime bootSp s t)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = [])
    {c x k : ssa.ValId} {yes no : ssa.BlockId} {ys ns : alloc.vec.Vec ssa.ValId}
    (ok : CmpRowOk arch abi prog s.func fc t.frame.point.pc c x k yes ys.val no ns.val)
    {dsts args : alloc.vec.Vec ssa.ValId} (hd : dsts.val = [c]) (ha : args.val = [x, k])
    {blk blk' : FullSsa.Block} {names : ExtCtx} {link link' : Link} {resume : Option Edge}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? = some blk)
    (lowered : instrExt names fc.fn fc.base fc.entry (.Prim dsts (.Cmp .EqExact) args none) link
      resume = some blk)
    (row' : (code.blocks t.frame.point.modAtom)[t.frame.point.pc + 1]? = some blk')
    (lowered' : termBlockExt fc.fn fc.base fc.entry (.Branch c yes ys no ns) link'
      (t.frame.point.pc + 1) = some blk')
    (safe : FullSsa.step runtime code t ≠ .stuck)
    (safe' : ∀ t1, FullSsa.step runtime code t = .next [] t1 → FullSsa.step runtime code t1 ≠ .stuck) :
    ∃ t1 tr t', FullSsa.step runtime code t = .next [] t1 ∧
      FullSsa.step runtime code t1 = .next tr t' ∧ eraseInternalEvents tr = [] ∧
      t'.stack = t.stack ∧
      ∃ s', (∃ s₁, MachEvStep arch abi prog tbl runtime s [] s₁ ∧
          Det arch abi prog tbl runtime s [] s₁ ∧ Run arch abi prog tbl runtime s₁ [] s') ∧
        MachRel arch abi prog cert runtime bootSp s' t' := by
  obtain ⟨ops, k0, pre, key, w, eq, ne, hops, hk0, laid, preOk, ⟨lx, hlx, hkey⟩, hlk, imm, cmp,
    armY, armN⟩ := ok.ops
  obtain ⟨fc0, h0, -, hop, -, vals, typed⟩ := rel.here
  obtain rfl : fc = fc0 := Option.some.inj (hfc.symm.trans h0)
  obtain rfl : k0 = s.m.pc := Option.some.inj (hk0.symm.trans hop)
  obtain rfl := lowered_cmp hd ha ok.typeC lowered
  obtain ⟨ey, en, hey, hen, rfl⟩ := lowered_branch lowered'
  -- The first source step: the comparison's answer.
  obtain ⟨vx, vk, readX, readK, step1⟩ := step_cmp row safe
  have reprX : FullRepr (heapView arch prog s) (vlocWord arch s lx) vx := by
    obtain ⟨ty, hty, lane⟩ := vals x vx lx readX hlx
    obtain rfl : ssa.ValType.Term = ty :=
      Option.some.inj ((show _ = _ from ok.typeX).symm.trans (show _ = _ from hty))
    exact lane
  have reprK : FullRepr (heapView arch prog s) w vk := by
    obtain ⟨ty, hty, lane⟩ := vals k vk _ readK hlk
    obtain rfl : ssa.ValType.Term = ty :=
      Option.some.inj ((show _ = _ from ok.typeK).symm.trans (show _ = _ from hty))
    exact lane
  have answer : vx.exactEq vk = true ↔ vlocWord arch s lx = w := imm_exactEq_iff reprX reprK (.inr imm)
  -- The state after it, under the fused certificate.
  set pc := t.frame.point.pc with hpc
  set regs1 := t.frame.regs.write (slot fc.entry c) (.bool (vx.exactEq vk)) with hregs1
  set t1 := t.advance.withRegs regs1 with ht1
  set cert1 := cert.set s.func (fc.fused pc) with hcert1
  have hfc1 : cert1.funcs s.func = some (fc.fused pc) := by simp [hcert1, Cert.set]
  have rel0 : MachRel arch abi prog cert1 runtime bootSp s t :=
    machRel_cert rel top hfc hfc1 rfl rfl rfl
      (by show (if pc = pc + 1 then _ else _) = _; rw [if_neg (by omega)])
      (by show (if pc = pc + 1 then _ else _) = _; rw [if_neg (by omega)])
  have rel1 : MachRel arch abi prog cert1 runtime bootSp s t1 := by
    refine machRel_advance rel0 hfc1 ?_ ?_ ?_
    · show (if pc + 1 = pc + 1 then _ else _) = (if pc = pc + 1 then _ else _)
      rw [if_pos rfl, if_neg (by omega)]
    · intro id v l read hl
      have hl0 : fc.loc pc id = some l := by
        have h : (if pc + 1 = pc + 1 then fc.loc pc else fc.loc (pc + 1)) id = some l := hl
        rw [if_pos rfl] at h; exact h
      have ne : id ≠ c := fun e => by rw [e, ok.noLoc] at hl0; cases hl0
      rw [show (fc.fused pc).entry = fc.entry from rfl, read_write_operand, if_neg ne] at read
      exact vals id v l read hl0
    · intro id v read
      rw [show (fc.fused pc).entry = fc.entry from rfl, read_write_operand] at read
      by_cases same : id = c
      · rw [if_pos same] at read
        rw [← Option.some.inj read, same]
        exact ⟨.Bool, ok.typeC, trivial⟩
      · rw [if_neg same] at read
        exact typed id v read
  -- The second source step: the chosen edge.
  have readC : (operand fc.entry c).read t1.frame.regs = some (.bool (vx.exactEq vk)) := by
    show (operand fc.entry c).read regs1 = _
    rw [hregs1, read_write_operand, if_pos rfl]
  have step2 : FullSsa.step runtime code t1 =
      execEdge runtime t1 (if vx.exactEq vk = true then ey else en) := step_branch row' readC
  have safe2 := safe' t1 step1
  -- The machine: the row's moves and the comparison.
  have env0 := machRel_moveEnv rel
  obtain ⟨m1, run1, pc1, env1, keep1, view1, untouched1, words1⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok pre s rel.running hops laid
      preOk env0
  have keyWord : m1.regs key = vlocWord arch s lx := by
    have := words1 (.reg key) trivial (by rw [hkey]; exact ofVLoc_ne_none lx)
    rw [hkey] at this
    rw [← srcWord_ofVLoc]
    exact this
  rw [← pc1] at cmp
  obtain ⟨mc, m2, runc, pcc, runr, pc2, regs2, mem2, env2⟩ :=
    cmp_run (arch := arch) (abi := abi) (tbl := tbl) (runtime := runtime) (s := s) pok rel.running
      hops cmp
  have top1 : ∀ {target : ssa.BlockId} {vs : List ssa.ValId} {e : Edge},
      ArmOk arch abi prog s.func fc pc ops pre m2.pc target vs →
      edge fc.fn fc.base fc.entry target vs = some e →
      FullSsa.step runtime code t1 = execEdge runtime t1 e →
      ∃ tr t' m4, FullSsa.step runtime code t1 = .next tr t' ∧ eraseInternalEvents tr = [] ∧
        t'.stack = t.stack ∧
        Run arch abi prog tbl runtime { s with m := m2 } [] { s with m := m4 } ∧
        MachRel arch abi prog cert runtime bootSp { s with m := m4 } t' := by
    intro target vs e arm hedge step
    obtain ⟨tr, t', m4, hexec, htr, hstack, run4, rel4⟩ :=
      arm_top (tbl := tbl) runtime archOk abiOk hv pok fits rel1 hfc1 top hops env1 keep1 view1
        untouched1 words1 regs2 mem2 env2 (armOk_fused ok.noOp arm) hedge
        (by rw [← step]; exact safe2)
    refine ⟨tr, t', m4, step.trans hexec, htr, hstack, run4, ?_⟩
    -- Back to the real certificate: the target's row has a boundary, so it is not the `Branch`'s.
    obtain ⟨b, _, kt, hb, _, _, _, _, _, hkt, _⟩ := arm
    obtain ⟨_, rfl⟩ := edge_shape hb hedge
    have at' : t'.frame.point.pc = blockPc fc.fn fc.base target.val := execEdge_pc hexec
    have ne : t'.frame.point.pc ≠ pc + 1 := fun e => by
      rw [← at', e, ok.noOp] at hkt; cases hkt
    exact machRel_cert rel4 top hfc1 hfc rfl rfl rfl
      (by show _ = (if t'.frame.point.pc = pc + 1 then _ else _); rw [if_neg ne])
      (by show _ = (if t'.frame.point.pc = pc + 1 then _ else _); rw [if_neg ne])
  have finish : ∃ tr t' m4, FullSsa.step runtime code t1 = .next tr t' ∧
      eraseInternalEvents tr = [] ∧ t'.stack = t.stack ∧
      Run arch abi prog tbl runtime { s with m := m2 } [] { s with m := m4 } ∧
      MachRel arch abi prog cert runtime bootSp { s with m := m4 } t' := by
    by_cases hit : vx.exactEq vk = true
    · have same : m1.regs key = w := by rw [keyWord]; exact answer.mp hit
      rw [if_pos same] at pc2
      rw [if_pos hit] at step2
      exact top1 (by rw [pc2]; exact armY) hey step2
    · have differ : m1.regs key ≠ w := by rw [keyWord]; exact fun e => hit (answer.mpr e)
      rw [if_neg differ] at pc2
      rw [if_neg hit] at step2
      exact top1 (by rw [pc2]; exact armN) hen step2
  obtain ⟨tr, t', m4, step, htr, hstack, run4, rel'⟩ := finish
  -- A first step: the end of the row's moves or the comparison is past the boundary.
  have ne : mc.pc ≠ s.m.pc := by rw [pcc, pc1]; omega
  obtain ⟨s₁, e1, d1, r1⟩ := Run.first_step
    (by simpa only [List.nil_append] using run1.trans runc) (state_m_ne ne)
  refine ⟨t1, tr, t', step1, step, htr, hstack, { s with m := m4 }, ⟨s₁, e1, d1, ?_⟩, rel'⟩
  simpa only [List.nil_append] using (r1.trans runr).trans run4

end BeamcProofs.Sim.F0

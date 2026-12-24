/-
# F0 templates: `make_fun`

Certificate row `make_fun_row` (`crates/beamc-core/src/mach_verify/cert.rs`, `MakeFunRowOk`):
`Moves; LeaSym A(1), XEntry(callee); Moves; CallRt MakeFun sp` with the next row right after the
call: the free variables in `X(j)`, `A(1)` the callee's x-entry, `A(2) = arity - n`, `A(3) = n`
(`ctx` implicit: the native thunk reads the pinned register), `dst` in `CRET` at the next row, and
every other value the next row locates where the moves read it from here and safe across the
collecting call (`CallSafe`).

`CallRt MakeFun` is the collecting OSBODY row `osBodyRow true true [] (fun _ => 0) .makeFun`
(`entryOf (.rt .MakeFun)`, R-RT-MakeFun): no event, the world unchanged, and in the return register
a closure of the lambda whose x-entry is argument 1, of user arity argument 2, over the captures in
`x_regs[0..n)`, with the FunT index `Prog.funIndexAt` of that lambda (`RowSem.makeFun`).

**Lemma** (`make_fun_hop`): from the row's boundary, the run reaches the `MakeFun` call with
`CallSiteOk` and the row's `pre`; for every step the row allows, the call emits no event and the
state after it is the next row's boundary, where `MachRel` holds with the source's `makeFun` step
(the closure of the lowered row, `CoreToFullSsa.instr` of `MakeFun`, written to `dst`).

**Named premises** (`MakeFunLink`, all of the existing row `FUNINDEX-OF-IMAGE`: what the image's
FunT and x-entries say about the lowered closure): the callee's x-entry symbol resolves to the
callee (`funcAt`), the callee's module is the closure's, its FunT index (`Prog.funIndexAt`) is the
lowered closure's key, and the image's lambda table (`ConstArea.lambda`) has the closure at that
x-entry with its arity and capture count (`MakeFunLink.lambda`). A certified compile run gives all four
for every `CallRt MakeFun` of its program (`Top/MakeFunLinkOfImage.lean`, `makeFunLink_of_op`).
`MakeFun` is not admitted (`CERTIFIED_RT_THUNKS`; the closure identity
gate is `Top/ClosureKeyUnique.lean`, `U-RT-FUN-ROWS` is open); this file is the Lean row its admission needs.
-/
import BeamcProofs.Sim.F0.ColdCollect
import BeamcProofs.Sim.F0.Return

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open MachEv MachRel

variable {W : Type}

/-- The x-register word offset `j` of the context (the `Ctxw` source of `X(j)`). -/
abbrev xOff (abi : Abi) (j : Nat) : BitVec 64 := BitVec.ofNat 64 (abi.ctxOff (.xReg j))

/-- **The certificate of a `MakeFun dst callee free` row** at `pc` of function `g`, `arity` the
callee's parameter count.

A hand-written Lean mirror of the certificate checker's `make_fun_row`
(`crates/beamc-core/src/mach_verify/cert.rs`) with the user-arity bound `arityLt` (the closure's
arity word is a `u32`, `FullRepr.closure`; `make_fun_row` gains the check when its row is wired
into `check_row`). That the extracted checker accepting implies it is the open scoreboard row
`VERIFY-LINEAR-ROWS`. -/
structure MakeFunRowOk (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (g : Nat)
    (fc : FuncCert) (pc : Nat) (dst : ssa.ValId) (callee : Nat) (free : List ssa.ValId)
    (arity : Nat) : Prop where
  ops : ∃ (ops m0 m2 : List mach.MachOp) (k : Nat) (d : Std.U8) (cg spt : Std.U32)
      (a1 a2 a3 : Nat) (rs : List FLoc),
    prog.funcs[g]? = some ops ∧ fc.opAt pc = some k ∧
    (∀ i (h : i < m0.length), ops[k + i]? = some m0[i]) ∧
    (MovesOk arch abi prog g m0) ∧
    ops[k + m0.length]? = some (.LeaSym d (.XEntry cg)) ∧ IsGpr d ∧ d.val = a1 ∧
    cg.val = callee ∧
    arch.cArgs[1]? = some a1 ∧ arch.cArgs[2]? = some a2 ∧ arch.cArgs[3]? = some a3 ∧
    (∀ i (h : i < m2.length), ops[k + m0.length + 1 + i]? = some m2[i]) ∧
    (MovesOk arch abi prog g m2) ∧
    ops[k + m0.length + 1 + m2.length]? = some (.CallRt .MakeFun spt) ∧
    prog.stackRoots g (k + m0.length + 1 + m2.length + 1) = some rs ∧
    CallCert arch prog tbl g (k + m0.length + 1 + m2.length) (.rt .MakeFun) ∧
    fc.opAt (pc + 1) = some (k + m0.length + 1 + m2.length + 1) ∧
    movesSrc arch m2 (.reg a1) = .reg a1 ∧
    movesSrc arch m2 (.reg a2) = .imm (BitVec.ofNat 64 (arity - free.length)) ∧
    movesSrc arch m2 (.reg a3) = .imm (BitVec.ofNat 64 free.length) ∧
    (∀ j a, free[j]? = some a → j < abi.xRegs ∧ SsaSym.TyIs fc.fn a .Term ∧
      ∃ l, fc.loc pc a = some l ∧ movesSrc arch m2 (.ctxw (xOff abi j)) = .ctxw (xOff abi j) ∧
        movesSrc arch m0 (.ctxw (xOff abi j)) = Src.ofVLoc l) ∧
    ∀ id l', fc.loc (pc + 1) id = some l' →
      (id = dst → Src.ofVLoc l' = .reg arch.retReg) ∧
      (id ≠ dst → ∃ l, fc.loc pc id = some l ∧ SrcOk arch abi prog g (Src.ofVLoc l') ∧
        CallSafe arch fc.fn rs id (Src.ofVLoc l') ∧
        movesSrc arch m2 (Src.ofVLoc l') = Src.ofVLoc l' ∧ Src.ofVLoc l' ≠ .reg a1 ∧
        movesSrc arch m0 (Src.ofVLoc l') = Src.ofVLoc l)
  dstTerm : SsaSym.TyIs fc.fn dst .Term
  freeLe : free.length ≤ abi.xRegs
  arityLt : arity - free.length < 2 ^ 32
  roots : RootsInFrame arch prog g
  raFrame : ∀ r, arch.raReg = some r → prog.frameSize g ≠ 0

/-- **What the image says about the lowered closure** (`FUNINDEX-OF-IMAGE`): the x-entry symbol of
`callee` in function `g`'s constants resolves to `callee`, whose module is `modAtom` and whose FunT
index is `key` (the lowered `MakeFun`'s `closureKey`); and the image has that lambda with `arity`
arguments and `n` captures at that x-entry (`MakeFunLinkOfImage.makeFunLink_compiled`). -/
structure MakeFunLink (prog : Prog) (g callee modAtom key arity n : Nat) : Prop where
  xentry : ∀ cg : Std.U32, cg.val = callee →
    prog.funcAt ((prog.consts g).syms (.XEntry cg)) = some callee
  lambda : ∀ cg : Std.U32, cg.val = callee →
    prog.literals.lambda modAtom key arity n = some (wordU ((prog.consts g).syms (.XEntry cg)))
  modAtom : prog.modAtom callee = modAtom
  funIndex : prog.funIndexAt callee = some key

/-- `LeaSym` writes its destination only. -/
theorem srcWord_lea {arch : Arch} {m : MState} {d : Nat} {v : BitVec 64} {l : Src}
    (dsp : d ≠ arch.spReg) (dctx : d ≠ arch.ctxReg) (ne : l ≠ .reg d) :
    srcWord arch (m.set d v).adv l = srcWord arch m l := by
  cases l with
  | reg r =>
    have : r ≠ d := fun h => ne (by rw [h])
    simp [srcWord, MState.set, MState.adv, Function.update, this]
  | slot o => simp [srcWord, MState.set, MState.adv, Function.update, Ne.symm dsp]
  | ctxw o => simp [srcWord, MState.set, MState.adv, Function.update, Ne.symm dctx]
  | xw o => simp [srcWord, MState.set, MState.adv, Function.update, Ne.symm dctx]
  | imm w => rfl
  | none => rfl

/-- Two lists of values a list of words represents are equal (`FullRepr` is functional). -/
theorem argsRepr_functional (functional : FullReprFunctional) {h : HeapView} :
    ∀ {ws : List (BitVec 64)} {vs vs' : List FullVal}, ArgsRepr h ws vs → ArgsRepr h ws vs' →
      vs = vs'
  | [], _, _, .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons r rs, .cons r' rs' =>
    by rw [functional _ _ _ _ r r', argsRepr_functional functional rs rs']

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert}

/-- **`make_fun`.** From the row's boundary the run reaches the `MakeFun` call with `CallSiteOk`
and the row's `pre`; for every step the row allows, the call emits no event and `MachRel` holds
right after it with the source's step `t ⟶ t'` (`dst` bound to the lowered closure, the rest
kept, the next row). -/
theorem make_fun_hop (runtime : Runtime W)
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (hv : HeapViewWriteOutside) (pok : ProgOk prog)
    (functional : FullReprFunctional) (xSmall : abi.xRegs < 2 ^ 32)
    (fits : prog.FrameFits arch) (rel : MachRel arch abi prog cert runtime bootSp s t)
    (parity : prog.frameSize s.func = 0 ∨ (prog.frameSize s.func + arch.raPush) % 16 = 0)
    (hfc : cert.funcs s.func = some fc) (top : s.frames = [])
    (a1Free : ∀ a1, arch.cArgs[1]? = some a1 → a1 ∉ pinned arch)
    {dst : ssa.ValId} {callee arity modAtom key : Nat} {free : List ssa.ValId}
    (ok : MakeFunRowOk arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) s.func fc
      t.frame.point.pc dst callee free arity)
    (link : MakeFunLink prog s.func callee modAtom key (arity - free.length) free.length)
    {caps : List FullVal}
    (reads : (free.map (Opt.Extracted.CoreToFullSsa.operand fc.entry)).mapM
      (Operand.read t.frame.regs) = some caps)
    {t' : FullMachine.State W}
    (hpoint : t'.frame.point = { t.frame.point with pc := t.frame.point.pc + 1 })
    (hregs : t'.frame.regs = t.frame.regs.write (Opt.Extracted.CoreToFullSsa.slot fc.entry dst)
      (.fn (.local modAtom key (arity - free.length)) caps))
    (hhand : t'.frame.handlers = t.frame.handlers)
    (hcaught : t'.frame.caught = t.frame.caught) (hstack : t'.stack = t.stack)
    (hworld : t'.process.world = t.process.world) (hmail : t'.process.mailbox = t.process.mailbox) :
    let tbl := abiTable (W := W) arch thunkOf unpack exportOf
    ∃ sc, Run arch abi prog tbl runtime s [] sc ∧
      tbl.calleeAt prog sc.func sc.m.pc = some (.rt .MakeFun) ∧
      CallSiteOk arch abi prog (tbl.row (.rt .MakeFun)) (.rt .MakeFun) sc ∧
      ChainHereF arch prog tbl sc ∧
      (tbl.row (.rt .MakeFun)).sem.pre arch abi prog sc ∧
      ∀ tr sy, RowSat arch abi prog runtime tbl.signals (tbl.row (.rt .MakeFun)) sc tr sy →
        tr = [] ∧ MachRel arch abi prog cert runtime bootSp sy t' := by
  intro tbl
  obtain ⟨ops, m0, m2, k, d, cg, spt, a1, a2, a3, rs, hops, hk, laid0, ok0, hlea, hdG, hd, hcg,
    ha1, ha2, ha3, laid2, ok2, hcall, hrs, hcc, hnext, m2a1, m2a2, m2a3, freeLocs, locs⟩ := ok.ops
  obtain ⟨fc0, hfc0, hmod, hop, henv, vals0, typed⟩ := rel.here
  have efc : fc0 = fc := Option.some.inj (hfc0.symm.trans hfc)
  subst fc0
  obtain rfl : k = s.m.pc := Option.some.inj (hk.symm.trans hop)
  have spP : arch.spReg ∈ pinned arch := by simp [pinned]
  have ctxP : arch.ctxReg ∈ pinned arch := by simp [pinned]
  have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
  have a1NP : a1 ∉ pinned arch := a1Free a1 ha1
  have a1sp : a1 ≠ arch.spReg := fun h => a1NP (h ▸ spP)
  have a1ctx : a1 ≠ arch.ctxReg := fun h => a1NP (h ▸ ctxP)
  have a1heap : a1 ≠ arch.heapReg := fun h => a1NP (h ▸ heapP)
  have envS := machRel_moveEnv rel
  -- The moves before the `LeaSym`.
  obtain ⟨m1, run1, pc1, env1, keep1, view1, untouched1, words1⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok m0 s rel.running hops laid0 ok0
      envS
  -- `LeaSym A(1), XEntry(callee)`.
  let xe := m1.env.syms (.XEntry cg)
  let m1' := (m1.set d.val xe).adv
  have leaAt : ops[m1.pc]? = some (.LeaSym d (.XEntry cg)) := by rw [pc1]; exact hlea
  have eLea : MachEvStep arch abi prog tbl runtime { s with m := m1 } [] { s with m := m1' } :=
    .localOp rel.running hops (.leaSym leaAt hdG) (.of_mem rfl)
  have deLea : Det arch abi prog tbl runtime { s with m := m1 } [] { s with m := m1' } :=
    step_local' (s := { s with m := m1 }) pok rel.running hops (.leaSym leaAt hdG)
      (wkAt_ops (s := { s with m := m1 }) hops leaAt (by simp [Quiet]))
  have keepL : ∀ r ∈ pinned arch, m1'.regs r = s.m.regs r := by
    intro r hr
    have : r ≠ d.val := fun h => a1NP (by rw [← hd, ← h]; exact hr)
    show Function.update m1.regs d.val xe r = _
    rw [Function.update_of_ne this]; exact keep1 r hr
  have viewL : heapView arch prog ({ s with m := m1' } : MachEv.State W) = heapView arch prog s :=
    (heapView_eq (arch := arch) (prog := prog) (s := ({ s with m := m1 } : MachEv.State W))
      (s' := ({ s with m := m1' } : MachEv.State W)) rfl
      (by show Function.update m1.regs d.val xe arch.heapReg = m1.regs arch.heapReg
          rw [Function.update_of_ne (by rw [hd]; exact Ne.symm a1heap)]) rfl).trans view1
  have wordL : ∀ l, l ≠ .reg a1 → srcWord arch m1' l = srcWord arch m1 l := fun l ne =>
    srcWord_lea (by rw [hd]; exact a1sp) (by rw [hd]; exact a1ctx) (by rw [hd]; exact ne)
  have envL : MoveEnv arch abi prog ({ s with m := m1' } : MachEv.State W)
      (ctxWord abi s .heapLimit).toNat :=
    envS.with (keepL _ spP) (keepL _ ctxP) (keepL _ heapP)
      (untouched1 _ (untouched_ctx abiOk envS (fun _ h => by cases h)))
  have untL : ∀ a, Untouched arch abi prog s a →
      Untouched arch abi prog ({ s with m := m1' } : MachEv.State W) a := by
    intro a ⟨f1, f2, f3, f4⟩
    refine ⟨f1, ?_, f3, f4⟩
    show a.toNat + 8 ≤ (m1'.regs arch.spReg).toNat ∨
      (m1'.regs arch.spReg).toNat + (prog.frameSize s.func - saveBytes arch prog s.func) ≤ a.toNat
    rw [keepL _ spP]; exact f2
  -- The moves after it.
  obtain ⟨m2', run2, pc2, env2, keep2, view2, untouched2, words2⟩ :=
    moves_run (tbl := tbl) (runtime := runtime) archOk abiOk hv pok m2
      ({ s with m := m1' } : MachEv.State W) rel.running hops
      (by intro i h; show ops[m1.pc + 1 + i]? = _; rw [pc1]; exact laid2 i h) ok2 envL
  have pin2 : ∀ r ∈ pinned arch, m2'.regs r = s.m.regs r := fun r hr => by
    rw [keep2 r hr]; exact keepL r hr
  have unt2 : ∀ a, Untouched arch abi prog s a → m2'.mem.read64 a = s.m.mem.read64 a :=
    fun a ua => by rw [untouched2 a (untL a ua)]; exact untouched1 a ua
  let sc : MachEv.State W := { s with m := m2' }
  have pcC : m2'.pc = s.m.pc + m0.length + 1 + m2.length := by
    rw [pc2]; show m1.pc + 1 + _ = _; rw [pc1]
  have callAt : prog.opAt s.func m2'.pc = some (.CallRt .MakeFun spt) :=
    opAt_of hops (by rw [pcC]; exact hcall)
  have callee' : tbl.calleeAt prog sc.func sc.m.pc = some (.rt .MakeFun) := by
    show (abiTable (W := W) arch thunkOf unpack exportOf).calleeAt prog s.func m2'.pc = _
    simp [AbiTable.calleeAt, callAt]
  have siteOk : CallSiteOk arch abi prog (tbl.row (.rt .MakeFun)) (.rt .MakeFun) sc :=
    machRel_callSiteOk rel parity (pin2 _ spP) (pin2 _ ctxP) (by rw [pcC]; exact hcc)
      (by intro fr h; rw [top] at h; cases h) (by have := archOk.raPush_le; omega)
  have runC : Run arch abi prog tbl runtime s [] sc := by
    simpa only [List.nil_append] using run1.trans ((Run.single eLea deLea).trans run2)
  have viewC : heapView arch prog sc = heapView arch prog s := view2.trans viewL
  -- The call's arguments.
  have arg1 : arch.arg sc.m 1 = (prog.consts s.func).syms (.XEntry cg) := by
    have w := words2 (.reg a1) trivial (by rw [m2a1]; simp)
    rw [m2a1] at w
    have e1 : m1.env = prog.consts s.func := env1.trans henv
    simp only [Arch.arg, ha1]
    show srcWord arch m2' (.reg a1) = _
    rw [w]
    show Function.update m1.regs d.val xe a1 = _
    rw [← hd, Function.update_self]
    show m1.env.syms (.XEntry cg) = _
    rw [e1]
  have arg2 : arch.arg sc.m 2 = BitVec.ofNat 64 (arity - free.length) := by
    have w := words2 (.reg a2) trivial (by rw [m2a2]; simp)
    rw [m2a2] at w
    simp only [Arch.arg, ha2]
    exact w
  have arg3 : arch.arg sc.m 3 = BitVec.ofNat 64 free.length := by
    have w := words2 (.reg a3) trivial (by rw [m2a3]; simp)
    rw [m2a3] at w
    simp only [Arch.arg, ha3]
    exact w
  have lenCaps : caps.length = free.length := by
    have := (List.mapM_eq_some_iff_forall₂.mp reads).length_eq
    simpa using this.symm
  -- The captures in the `ctx` x registers represent the source's values.
  have xW : ∀ j a l, free[j]? = some a → j < abi.xRegs → fc.loc t.frame.point.pc a = some l →
      movesSrc arch m2 (.ctxw (xOff abi j)) = .ctxw (xOff abi j) →
      movesSrc arch m0 (.ctxw (xOff abi j)) = Src.ofVLoc l →
      ctxWord abi sc (.xReg j) = vlocWord arch s l := by
    intro j a l _ hj _ h2 h0
    have xo : XOff abi (xOff abi j) :=
      ⟨j, hj, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := abiOk.small (.xReg j) hj; omega)]⟩
    have w2 := words2 (.ctxw (xOff abi j)) xo (by rw [h2]; simp)
    rw [h2, wordL _ (by simp)] at w2
    have w1 := words1 (.ctxw (xOff abi j)) xo (by rw [h0]; exact ofVLoc_ne_none l)
    rw [h0, srcWord_ofVLoc] at w1
    show m2'.mem.read64 _ = _
    rw [← w1, ← w2]
    show _ = m2'.mem.read64 (m2'.regs arch.ctxReg + _)
    rw [pin2 _ ctxP, rel.ctx.1]
  have capsRep : ArgsRepr (heapView arch prog sc)
      ((List.range caps.length).map (fun i => xWord abi sc i)) caps := by
    have rel1 := List.mapM_eq_some_iff_forall₂.mp reads
    refine List.forall₂_iff_get.mpr ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.length_map, List.length_range] at h1
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    have hi : i < free.length := by omega
    have ha : free[i]? = some free[i] := List.getElem?_eq_getElem hi
    obtain ⟨hix, hterm, l, hl, h2', h0⟩ := freeLocs i free[i] ha
    have readI : (Opt.Extracted.CoreToFullSsa.operand fc.entry free[i]).read t.frame.regs =
        some caps[i] := by
      have := (List.forall₂_iff_get.mp rel1).2 i (by simp; omega) h2
      simpa using this
    obtain ⟨ty, hty, lane⟩ := vals0 free[i] caps[i] l readI hl
    obtain rfl : ty = .Term :=
      Option.some.inj ((show _ = _ from hty).symm.trans (show _ = _ from hterm))
    rw [xWord_lt hix, xW i free[i] l ha hix hl h2' h0, viewC]
    exact lane
  have nSmall : free.length < 2 ^ 64 := by have := ok.freeLe; omega
  have pre : (tbl.row (.rt .MakeFun)).sem.pre arch abi prog sc := by
    show RowSem.pre arch abi prog .makeFun sc
    refine ⟨callee, key, caps, ?_, link.funIndex, ?_, Nat.le_trans (by rw [lenCaps]; exact ok.freeLe) abi.xRegs_le, capsRep, ?_, ?_⟩
    · rw [arg1]; exact link.xentry cg hcg
    · rw [arg3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nSmall, lenCaps]
    · rw [arg2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := ok.arityLt; omega)]
      exact ok.arityLt
    · rw [arg2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := ok.arityLt; omega), arg1,
        link.modAtom, lenCaps]
      exact link.lambda cg hcg
  refine ⟨sc, runC, callee', siteOk, chainHereF_of_rel rel top pin2 unt2, pre, ?_⟩
  intro tr sy sat
  obtain ⟨cr, w₁, holds, hw⟩ :=
    osBody_collect rfl (by simp) (Nat.zero_le _) (show RowSat arch abi prog runtime tbl.signals
      (osBodyRow true true [] (fun _ => 0) .makeFun) sc tr sy from sat) rel.noExit
  obtain ⟨htr, hw₁, f', index', caps', hf', hidx, hlen', -, capsRep', closure, -⟩ := holds
  subst hw₁
  refine ⟨htr, ?_⟩
  -- The resolver's closure is the source's.
  obtain rfl : callee = f' := by
    rw [arg1, link.xentry cg hcg] at hf'; exact Option.some.inj hf'
  obtain rfl : key = index' := by rw [link.funIndex] at hidx; exact Option.some.inj hidx
  have lenCaps' : caps'.length = caps.length := by
    rw [← hlen', arg3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nSmall, lenCaps]
  rw [lenCaps'] at capsRep'
  obtain rfl : caps = caps' := (argsRepr_functional functional capsRep' capsRep).symm
  rw [arg2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := ok.arityLt; omega), link.modAtom]
    at closure
  -- After the call.
  have funcY : sy.func = s.func := cr.func
  have spY : sy.m.regs arch.spReg = s.m.regs arch.spReg := by rw [cr.sp]; exact pin2 _ spP
  have envC : MoveEnv arch abi prog sc (ctxWord abi s .heapLimit).toNat :=
    envS.with (pin2 _ spP) (pin2 _ ctxP) (pin2 _ heapP)
      (unt2 _ (untouched_ctx abiOk envS (fun _ h => by cases h)))
  have sepC : Separated arch abi sc := sep_after abiOk rel pin2 unt2
  have sepY : Separated arch abi sy := cr.sep sepC
  have xpY : XExtraPlaced abi sy := cr.xplace (xplace_after abiOk rel unt2)
  have envY : MoveEnv arch abi prog sy (ctxWord abi sy .heapLimit).toNat :=
    { ctx := by rw [cr.ctxReg, cr.ctxAddr]; exact envC.ctx
      lo := by rw [spY, cr.stackLo]; exact envS.lo
      room := by rw [spY, cr.stackTop, funcY]; exact envS.room
      heap := sepY.1
      stackYoung := sepY.2.1
      ctxw := sepY.2.2.1
      ent := by rw [cr.entered, funcY]; exact rel.entered
      xpin := xpY.1
      xctx := xpY.2.2
      xyoung := xpY.2.1 }
  have hrsC : prog.stackRoots sc.func (sc.m.pc + 1) = some rs := by
    show prog.stackRoots s.func (m2'.pc + 1) = _; rw [pcC]; exact hrs
  have eta : sy = { s with m := sy.m, proc := sy.proc } :=
    state_eta funcY (by rw [cr.frames]) (by rw [cr.running]; exact rel.running.symm) cr.stackTop
      cr.stackLo cr.entered
  -- Stack words above the slot area survive the call.
  have stackWord : ∀ a, Untouched arch abi prog s a → (s.m.regs arch.spReg).toNat ≤ a.toNat →
      a.toNat + 8 ≤ s.stackTop.toNat → a.toNat % 8 = 0 → sy.m.mem.read64 a = s.m.mem.read64 a := by
    intro a ua lo hi al
    have inS : InStack arch sc a.toNat := ⟨by show (m2'.regs _).toNat ≤ _; rw [pin2 _ spP]; exact lo, hi⟩
    rcases cr.stack a.toNat inS al with h | h
    · rw [bv_ofNat_toNat] at h; rw [h]; exact unt2 a ua
    · rw [bv_ofNat_toNat] at h
      exfalso
      obtain ⟨-, frame, -⟩ := ua
      refine not_root envC ok.roots top ?_ hi (machRoots_sub h)
      show (m2'.regs arch.spReg).toNat + _ ≤ _
      rw [pin2 _ spP]
      rcases frame with h' | h'
      · omega
      · exact h'
  have notXsl : ∀ i, CtxField.stackLimit ≠ .xReg i := fun _ h => by cases h
  have limitY : ctxWord abi sy .stackLimit = ctxWord abi s .stackLimit := by
    rw [cr.ctxKept _ (by simp [List.not_mem_nil]) notXsl (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)]
    exact unt2 _ (untouched_ctx abiOk envS notXsl)
  have viewF : heapView arch prog ({ s with m := sy.m, proc := sy.proc } : MachEv.State W) =
      heapView arch prog sy := by rw [← eta]
  obtain ⟨ra, hra, raAbove, raBelow, raAl⟩ :=
    raLoc_slot (bootSp := bootSp) archOk fits rel top ok.raFrame
  rw [eta]
  apply machRel_rebuild rel top hfc spY (by rw [cr.ctxReg]; exact pin2 _ ctxP) cr.ctxAddr
    (fun a h => by
      rw [hra] at h; cases h
      have ua : Untouched arch abi prog s ra := untouched_of_stack envS raAbove raBelow
      exact stackWord ra ua (by omega) raBelow raAl)
    (fun r h => by rw [hra] at h; cases h)
    (by rw [← eta]; exact limitY)
    (by rw [← eta]; exact sepY)
    (by rw [← eta]; exact xpY)
    (by rw [cr.env, funcY]; exact henv.symm)
    (by rw [hpoint]) hstack hhand hcaught
    ?_ (by rw [cr.pending]; exact rel.noExit)
    (by rw [hpoint, cr.pc]; show fc.opAt (t.frame.point.pc + 1) = some (m2'.pc + 1)
        rw [pcC]; exact hnext)
    ?_ ?_
  · -- The arrivals ahead: the boundary's pending ones, then the row's.
    obtain ⟨pending, hfp, mail0⟩ := rel.ahead
    obtain ⟨msgs, hfm, lenLe, argsNew⟩ := hw
    refine ⟨pending ++ msgs, ?_, ?_⟩
    · show runtime.Fetches sy.proc.pid t'.process.world (pending ++ msgs) none sy.proc.world
      rw [hworld, cr.pid]
      exact Runtime.Fetches.trans hfp hfm
    · rw [viewF, hmail, List.map_append, ← List.append_assoc,
        ← List.take_append_drop sc.proc.mailbox.length sy.proc.mailbox]
      refine List.rel_append ?_ ?_
      · rw [show heapView arch prog s = heapView arch prog sc from viewC.symm] at mail0
        obtain ⟨-, keep⟩ := cr.relocated.2.1
        have lenT : (sy.proc.mailbox.take sc.proc.mailbox.length).length =
            sc.proc.mailbox.length := by
          rw [List.length_take]; omega
        apply List.forall₂_iff_get.mpr
        refine ⟨by rw [lenT]; exact (List.forall₂_iff_get.mp mail0).1, fun i h1 h2 => ?_⟩
        have h1' : i < sc.proc.mailbox.length := by rw [← lenT]; exact h1
        have repr := (List.forall₂_iff_get.mp mail0).2 i h1' h2
        obtain ⟨w', hw', repr'⟩ := keep i _ _ (List.getElem?_eq_getElem h1') repr
        have hi : i < sy.proc.mailbox.length := by omega
        rw [List.getElem?_eq_getElem hi] at hw'
        cases hw'
        simpa only [List.get_eq_getElem, List.getElem_take] using repr'
      · exact argsNew
  · -- The values at the next row.
    rw [hregs, hpoint]
    intro id x l' read hl'
    obtain ⟨isDst, notDst⟩ := locs id l' hl'
    rw [viewF]
    by_cases hid : id = dst
    · subst hid
      have hx : x = .fn (.local modAtom key (arity - free.length)) caps := by
        simp only [Opt.Extracted.CoreToFullSsa.operand, Operand.read, RegFile.write,
          if_pos] at read
        exact (Option.some.inj read).symm
      refine ⟨.Term, ok.dstTerm, ?_⟩
      show FullRepr _ (vlocWord arch ({ s with m := sy.m, proc := sy.proc } : MachEv.State W) l') x
      rw [← srcWord_ofVLoc, isDst rfl, hx]
      exact closure
    · have readOld : (Opt.Extracted.CoreToFullSsa.operand fc.entry id).read t.frame.regs = some x := by
        have ne : Opt.Extracted.CoreToFullSsa.slot fc.entry dst ≠
            Opt.Extracted.CoreToFullSsa.slot fc.entry id :=
          fun h => hid (Opt.Extracted.CoreToFullSsa.slot_injective _ h).symm
        simpa [Opt.Extracted.CoreToFullSsa.operand, Operand.read, RegFile.write, ne] using read
      obtain ⟨l, hl, okL', safe, m2l, nea1, m0l⟩ := notDst hid
      obtain ⟨ty, hty, lane⟩ := vals0 id x l readOld hl
      -- The word at `l'` at the call is the word at `l` at the boundary.
      have wordC : srcWord arch m2' (Src.ofVLoc l') = vlocWord arch s l := by
        rw [words2 _ okL' (by rw [m2l]; exact ofVLoc_ne_none l'), m2l, wordL _ nea1,
          words1 _ okL' (by rw [m0l]; exact ofVLoc_ne_none l), m0l, srcWord_ofVLoc]
      have wordF : vlocWord arch ({ s with m := sy.m, proc := sy.proc } : MachEv.State W) l' =
          srcWord arch sy.m (Src.ofVLoc l') := by
        rw [← srcWord_ofVLoc]
      rw [wordF]
      rw [show heapView arch prog s = heapView arch prog sc from viewC.symm] at lane
      have lane' : LaneRepr (heapView arch prog sc) ty (srcWord arch m2' (Src.ofVLoc l')) x := by
        rw [wordC]; exact lane
      have spCY : sy.m.regs arch.spReg = sc.m.regs arch.spReg := cr.sp
      have tyFun : ∀ t1 t2, SsaSym.TyIs fc.fn id t1 → SsaSym.TyIs fc.fn id t2 → t1 = t2 :=
        fun t1 t2 h1 h2 => Option.some.inj ((show _ = _ from h1).symm.trans (show _ = _ from h2))
      refine ⟨ty, hty, ?_⟩
      generalize hc : Src.ofVLoc l' = c at safe okL' lane' ⊢
      cases c with
      | none => exact absurd hc (ofVLoc_ne_none l')
      | ctxw o => exact absurd safe (by simp [CallSafe])
      | xw o => exact absurd safe (by simp [CallSafe])
      | imm w =>
        cases ty with
        | Term => exact safe hty _ _ _ lane'
        | _ => exact lane'
      | reg r =>
        obtain ⟨rCsr, rootT, rootN⟩ := safe
        by_cases isT : SsaSym.TyIs fc.fn id .Term
        · obtain rfl := tyFun _ _ hty isT
          have inRoots : Loc.reg r ∈ machRoots arch abi prog sc (sc.m.pc + 1) 0 (osBodyWrites []) :=
            (reg_root_iff (s := sc) top hrsC r).mpr (rootT isT)
          exact cr.relocated.1 _ inRoots x lane'
        · have notRoot : Loc.reg r ∉ machRoots arch abi prog sc (sc.m.pc + 1) 0 (osBodyWrites []) :=
            fun h => rootN isT ((reg_root_iff (s := sc) top hrsC r).mp h)
          show LaneRepr _ ty (sy.m.regs r) x
          rw [cr.csrs r rCsr notRoot]
          cases ty with
          | Term => exact absurd hty isT
          | _ => exact lane'
      | slot o =>
        obtain ⟨oAl, rootT, rootN⟩ := safe
        have slotIn : SlotIn arch prog sc.func o := okL'
        by_cases isT : SsaSym.TyIs fc.fn id .Term
        · obtain rfl := tyFun _ _ hty isT
          have inRoots : Loc.slot (sc.m.regs arch.spReg + o) ∈
              machRoots arch abi prog sc (sc.m.pc + 1) 0 (osBodyWrites []) :=
            (slot_root_iff (s := sc) envC top ok.roots hrsC slotIn).mpr (rootT isT)
          have := cr.relocated.1 _ inRoots x lane'
          show FullRepr _ (sy.m.mem.read64 (sy.m.regs arch.spReg + o)) x
          rw [spCY]; exact this
        · have notRoot : Loc.slot (sc.m.regs arch.spReg + o) ∉
              machRoots arch abi prog sc (sc.m.pc + 1) 0 (osBodyWrites []) :=
            fun h => rootN isT ((slot_root_iff (s := sc) envC top ok.roots hrsC slotIn).mp h)
          have room := envC.room
          have lo := envC.lo
          have topLt := sc.stackTop.isLt
          unfold SlotIn at slotIn
          have aNat : (sc.m.regs arch.spReg + o).toNat = (sc.m.regs arch.spReg).toNat + o.toNat :=
            toNat_add_small _ _ (by omega)
          have spAl : (sc.m.regs arch.spReg).toNat % 8 = 0 := by
            have := siteOk.2.2.1
            rcases (show CallCert arch prog tbl s.func m2'.pc (.rt .MakeFun) by rw [pcC]; exact hcc).align
              with h | h <;> rw [h] at this <;> omega
          have inS : InStack arch sc (sc.m.regs arch.spReg + o).toNat := ⟨by omega, by omega⟩
          rcases cr.stack _ inS (by omega) with h | h
          · rw [bv_ofNat_toNat] at h
            show LaneRepr _ ty (sy.m.mem.read64 (sy.m.regs arch.spReg + o)) x
            rw [spCY, h]
            cases ty with
            | Term => exact absurd hty isT
            | _ => exact lane'
          · rw [bv_ofNat_toNat] at h; exact absurd h notRoot
  · -- The typing.
    rw [hregs]
    intro id x read
    by_cases hid : id = dst
    · subst hid
      have hx : x = .fn (.local modAtom key (arity - free.length)) caps := by
        simp only [Opt.Extracted.CoreToFullSsa.operand, Operand.read, RegFile.write,
          if_pos] at read
        exact (Option.some.inj read).symm
      subst hx
      exact ⟨.Term, ok.dstTerm, trivial⟩
    · have ne : Opt.Extracted.CoreToFullSsa.slot fc.entry dst ≠
          Opt.Extracted.CoreToFullSsa.slot fc.entry id :=
        fun h => hid (Opt.Extracted.CoreToFullSsa.slot_injective _ h).symm
      exact typed id x (by
        simpa [Opt.Extracted.CoreToFullSsa.operand, Operand.read, RegFile.write, ne] using read)

end BeamcProofs.Sim.F0

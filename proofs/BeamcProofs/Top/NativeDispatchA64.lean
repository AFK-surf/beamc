import BeamcProofs.Top.NativeRtA64
import BeamcProofs.Top.NativeEnvA64
import BeamcProofs.Top.NativeDispatchX86

/-!
# Every op's block on AArch64 (`a64Other`)

The AArch64 counterpart of `x86Other`: dispatch on the `MachEv` edge `Guard`'s `CanStep` gives
(runtime-call sites by `THUNK-RETURN-A64`). The engine-side facts of each op are `A64OpFacts`
(from ENC-IN-A64); `GrowStack` and `LeaSym` are named lanes (E4 narrow A64, ISA-DATA-RELOC).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top (Lane BlockExit RelSeg)

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI A64St W}
  {runtime : Runtime W} {reds : RedsBackend A64St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}
  {start : Nat → Nat → Bool}

/-- The words `ws` at op `k` of `f` run (any buffer holding them) within themselves to a state
related to the post `post` of the op's step. -/
def A64OpRun (code : List Std.U8) (relocs : List Reloc) (costs : Nat → Option Nat) (prog : Prog)
    (f k : Nat) (ws : List (BitVec 32)) (post : MState → MState → Prop) : Prop :=
  CodeAt code (opAddrOf prog f k) ws ∧ 0 < ws.length ∧
    (∀ code (s : A64St) (m : MState), CodeAt code s.pc ws → RegsRel m s →
      ∃ s' m', RunWithin (a64LTS code) A64St.pc s.pc (s.pc + 4 * ws.length) s s' ∧
        s'.pc = s.pc + 4 * ws.length ∧ post m m' ∧ RegsRel m' s') ∧
    A64PlainZone code relocs costs (opAddrOf prog f k) (opAddrOf prog f k + 4 * ws.length) ∧
    opAddrOf prog f (k + 1) = opAddrOf prog f k + 4 * ws.length

/-- One word `w` at `p`: an external `bl` relocated to `S`, no reduction site. -/
def A64ThunkBl (code : List Std.U8) (relocs : List Reloc) (costs : Nat → Option Nat) (p : Nat)
    (S : String) : Prop :=
  ∃ w : BitVec 32, CodeAt code p [w] ∧ A64ExternAt code relocs p ∧ w.getLsbD 31 = true ∧
    RelocAtA64 relocs p S ∧ costs p = none

/-- **The engine-side facts of every op** (AArch64), as `X86OpFacts`. -/
structure A64OpFacts (code : List Std.U8) (relocs : List Reloc) (costs : Nat → Option Nat)
    (mabi : Abi) (prog : Prog) (ret : Nat) (mask : Nat → Nat) (thunkOf : Nat → Option ThunkKind)
    (sym : Callee → String) (envOk : Nat → MachConsts → Prop) (symName : mach.SymRef → String) :
    Prop where
  layout : ∀ f ops, prog.funcs[f]? = some ops →
    A64LocalLayout ops code (opAddrOf prog f) (fun _ => none) (NotEnvAt ops)
  envLayout : ∀ f ops, prog.funcs[f]? = some ops →
    A64EnvLayout ops code relocs (opAddrOf prog f) (envOk f) symName
  envConsts : ∀ f, envOk f (prog.consts f)
  /-- The constants use AArch64's flag behaviour (`RegsRel.flagless`). -/
  flagless : ∀ f, (prog.consts f).logicFlags = false ∧ (prog.consts f).shiftFlags = false
  plain : ∀ f ops (m m' : MState), prog.funcs[f]? = some ops → MachStep ops m m' →
    (∀ l, ops[m.pc]? ≠ some (.Label l)) → (∀ d sym, ops[m.pc]? ≠ some (.LeaSym d sym)) →
    A64PlainZone code relocs costs (opAddrOf prog f m.pc) (localEnd (opAddrOf prog f) m.pc)
  movesEnc : MovesEnc (opAddrOf prog) prog
  movesJump : MovesJump (opAddrOf prog) prog
  saved : ∀ f, prog.saved Arch.a64 f = savedCsrs Arch.a64.csrs (mask f)
  frame : ∀ f k fr, (prog.opAt f k = some (.FrameEnter fr) ∨ prog.opAt f k = some (.FrameExit fr)) →
    A64FrameOk fr.val (mask f) ∧ prog.frameSize f = fr.val
  enter : ∀ f k fr, prog.opAt f k = some (.FrameEnter fr) → ∃ ws, A64OpRun code relocs costs prog f k ws
    (FrameEnterPost Arch.a64 (savedCsrs Arch.a64.csrs (mask f)) fr.val)
  exit : ∀ f k fr, prog.opAt f k = some (.FrameExit fr) → ∃ ws, A64OpRun code relocs costs prog f k ws
    (FrameExitPost Arch.a64 (savedCsrs Arch.a64.csrs (mask f)) fr.val)
  retAt : ∀ f k, prog.opAt f k = some .Ret →
    CodeAt code (opAddrOf prog f k) [encode.aarch64.RET.bv] ∧
      ¬ A64ExternAt code relocs (opAddrOf prog f k) ∧ NoRelocIn relocs (opAddrOf prog f k) 4 ∧
      costs (opAddrOf prog f k) = none
  trapAt : ∀ f k, prog.opAt f k = some .Trap → CodeAt code (opAddrOf prog f k) [encode.aarch64.BRK0.bv]
  trapNoSite : ∀ p, CodeAt code p [encode.aarch64.BRK0.bv] → costs p = none
  landing : prog.entryRet.toNat = ret
  /-- A call to a function: `bl` to its op 0 (direct; the veneer branch of `A64Reaches26` is not
  in the narrow build's statement yet). -/
  callAt : ∀ f k g n, prog.opAt f k = some (.CallFunc g n) → thunkOf g.val = none →
    g.val < prog.funcs.length →
    ∃ (w : BitVec 32) (imm26 : BitVec 26), CodeAt code (opAddrOf prog f k) [w] ∧
      decodeA64 w = some (.branch true imm26) ∧
      brTarget (opAddrOf prog f k) imm26.toInt = some (opAddrOf prog g.val 0) ∧
      A64PlainZone code relocs costs (opAddrOf prog f k) (opAddrOf prog f k + 4) ∧
      opAddrOf prog f (k + 1) = opAddrOf prog f k + 4
  tailAt : ∀ f k g, prog.opAt f k = some (.TailJmpFunc g) → thunkOf g.val = none →
    g.val < prog.funcs.length →
    ∃ (w : BitVec 32) (imm26 : BitVec 26), CodeAt code (opAddrOf prog f k) [w] ∧
      decodeA64 w = some (.branch false imm26) ∧
      brTarget (opAddrOf prog f k) imm26.toInt = some (opAddrOf prog g.val 0) ∧
      A64PlainZone code relocs costs (opAddrOf prog f k) (opAddrOf prog f k + 4)
  funcEntry : ∀ a f, prog.funcAt a = some f → XEntryStubA64 code relocs costs mabi prog a.toNat f
  callIndAt : ∀ f k r n, prog.opAt f k = some (.CallInd r n) → A64Reg r.val ∧ ∃ w : BitVec 32,
    CodeAt code (opAddrOf prog f k) [w] ∧ decodeA64 w = some (.blr (r.bv.setWidth 5)) ∧
    A64PlainZone code relocs costs (opAddrOf prog f k) (opAddrOf prog f k + 4) ∧
    opAddrOf prog f (k + 1) = opAddrOf prog f k + 4
  tailIndAt : ∀ f k r, prog.opAt f k = some (.TailJmpInd r) → A64Reg r.val ∧ ∃ w : BitVec 32,
    CodeAt code (opAddrOf prog f k) [w] ∧ decodeA64 w = some (.br (r.bv.setWidth 5)) ∧
    A64PlainZone code relocs costs (opAddrOf prog f k) (opAddrOf prog f k + 4)
  xretStub : XRetStubA64 code relocs costs mabi prog.xret.toNat
  /-- `CallRt s` (E4 `A64RtCallAt`): `bl #0` relocated to the thunk. -/
  rtCallAt : ∀ f k s n, prog.opAt f k = some (.CallRt s n) →
    A64ThunkBl code relocs costs (opAddrOf prog f k) (sym (.rt s))
  /-- A `CallFunc` to a native thunk (`field_func` thunk branch). -/
  thunkCallAt : ∀ f k g n kk, prog.opAt f k = some (.CallFunc g n) → thunkOf g.val = some kk →
    A64ThunkBl code relocs costs (opAddrOf prog f k) (sym (.thunk kk))

/-- **`FrameEnter` keeps the `ctx` heap-limit word** (AArch64). -/
theorem frameEnter_heapLimitA64 {ms : State W} {frame : Nat} {saved : List Nat} {m' : MState}
    (sep : Separated Arch.a64 mabi ms) (room : ms.stackLo.toNat + frame ≤ (ms.m.regs 31).toNat)
    (top : (ms.m.regs 31).toNat ≤ ms.stackTop.toNat)
    (post : FrameEnterPost Arch.a64 saved frame ms.m m') :
    m'.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) =
      ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) := by
  obtain ⟨wrap, -, stk⟩ := sep.2.2.1 .heapLimit trivial
  have out : ∀ a, ¬ (a - (ms.m.regs 31 - BitVec.ofNat 64 frame)).toNat < frame →
      m'.mem a = ms.m.mem a := post.2.2.2.2.1
  have tl := ms.stackTop.isLt
  have hfr : frame < 2 ^ 64 := by omega
  have hv : (BitVec.ofNat 64 frame).toNat = frame := Nat.mod_eq_of_lt hfr
  have hsp : (ms.m.regs 31 - BitVec.ofNat 64 frame).toNat = (ms.m.regs 31).toNat - frame := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hv]; omega), hv]
  apply MachEv.read64_congr
  intro i hi
  apply out
  intro hlt
  rw [BitVec.toNat_sub, hsp, byte_toNat _ i hi wrap] at hlt
  generalize (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)).toNat = A at hlt wrap stk
  generalize (ms.m.regs 31).toNat = S at hlt room top
  generalize ms.stackLo.toNat = L at room stk
  generalize ms.stackTop.toNat = T at top stk tl
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  rw [h64] at hlt wrap tl hfr
  rcases stk with h | h
  · rw [Nat.mod_eq_of_lt (by omega)] at hlt; omega
  · rw [show 18446744073709551616 - (S - frame) + (A + i) = (A + i - (S - frame)) + 18446744073709551616
      by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hlt
    omega

/-- **Every op starts a block** (AArch64, any program): dispatch on the `MachEv` edge. -/
theorem a64Other {inv : State W → Prop} {mask : Nat → Nat}
    (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedA64 prog) (allStart : ∀ f k, start f k = true)
    {sym : Callee → String} {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String}
    (F : A64OpFacts code relocs costs mabi prog ret mask tbl.thunkOf sym envOk symName)
    (hthunk : ThunkReturnA64 code relocs abi runtime reds costs mabi prog tbl sym)
    (noExit : ∀ w msgs e w', tbl.signals w msgs e w' → e = none)
    (restart : ∀ (ms : State W) c tr s', RowSat Arch.a64 mabi prog runtime tbl.signals (tbl.row c) ms tr s' →
      (tbl.row c).resumes = .restart → TopRetA64 mabi dep prog s' ∧ (s'.m.regs 31).toNat % 16 = 0)
    (growPlan : ∀ (t : EventState A64St W) (ms : State W) fr, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → A64Rel mabi prog ms t.cpu →
      TopRetA64 mabi dep prog ms → TopFactsA64 dep prog ms → Guard Arch.a64 mabi prog tbl ms →
      prog.opAt ms.func ms.m.pc = some (.GrowStack fr) →
      ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u)
    (leaSym : ∀ (t : EventState A64St W) (ms : State W) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → A64Rel mabi prog ms t.cpu →
      TopRetA64 mabi dep prog ms → TopFactsA64 dep prog ms → Guard Arch.a64 mabi prog tbl ms →
      prog.opAt ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u)
    {t : EventState A64St W} {ms : State W} (running : ms.outcome = .running)
    (pending : ms.proc.pendingExit = none) (hw : t.world = ms.proc.world)
    (rel : A64Rel mabi prog ms t.cpu) (top : TopRetA64 mabi dep prog ms)
    (facts : TopFactsA64 dep prog ms) (hinv : inv ms) (guard : Guard Arch.a64 mabi prog tbl ms)
    (nl : ∀ l, prog.opAt ms.func ms.m.pc ≠ some (.Label l)) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  by_cases hc : tbl.calleeAt prog ms.func ms.m.pc = none
  case neg =>
    obtain ⟨c, hcc⟩ := Option.ne_none_iff_exists'.mp hc
    have csok := guard.1 c hcc
    rcases calleeAt_cases hcc with ⟨s, n, hop, rfl⟩ | ⟨fr, hop, rfl⟩ | ⟨g, n, k, hop, hk, rfl⟩
    · obtain ⟨x, world⟩ := t
      simp only at hw rel
      subst hw
      obtain ⟨w, hb, ext, bl31, hr, noSite⟩ := F.rtCallAt _ _ _ _ hop
      rw [← rel.match_.1] at hb ext hr noSite
      exact rtSite_planA64 quiet pcOf hthunk running pending rel top facts allStart hcc csok hb ext
        bl31 hr noSite noExit (D.next _ _ _ hop (by unfold DepthKeeping; simp))
        (restartBlockA64 F.funcEntry restart D.entry allStart ms _)
    · exact growPlan t ms fr running pending hw rel top facts guard hop
    · obtain ⟨x, world⟩ := t
      simp only at hw rel
      subst hw
      obtain ⟨w, hb, ext, bl31, hr, noSite⟩ := F.thunkCallAt _ _ _ _ _ hop hk
      rw [← rel.match_.1] at hb ext hr noSite
      exact rtSite_planA64 quiet pcOf hthunk running pending rel top facts allStart hcc csok hb ext
        bl31 hr noSite noExit (D.next _ _ _ hop (by unfold DepthKeeping; simp))
        (restartBlockA64 F.funcEntry restart D.entry allStart ms _)
  obtain ⟨tr, ms', edge⟩ := guard.2.2.2.1 running hc runtime
  have opAt : ∀ {ops : List mach.MachOp} {op}, prog.funcs[ms.func]? = some ops →
      ops[ms.m.pc]? = some op → prog.opAt ms.func ms.m.pc = some op := by
    intro ops op fn h; simp only [Prog.opAt, fn, Option.bind_eq_bind, Option.bind_some]; exact h
  cases edge with
  | localOp _ fn mstep _ =>
    obtain ⟨op, hop⟩ := mstep.op_at
    have nl' : ∀ l, op ≠ .Label l := fun l h => nl l (opAt fn (h ▸ hop))
    by_cases lea : ∃ d sym, op = .LeaSym d sym
    · obtain ⟨d, sym, rfl⟩ := lea
      exact leaSym t ms d sym running pending hw rel top facts guard (opAt fn hop)
    have notLea : ∀ d sym, op ≠ .LeaSym d sym := fun d sym h => lea ⟨d, sym, h⟩
    have zone := F.plain _ _ _ _ fn mstep (fun l h => nl l (opAt fn h))
      (fun d sym h => notLea d sym (Option.some.inj (hop.symm.trans h)))
    have moves := moves_of F.movesEnc F.movesJump fn mstep (fun l h => nl l (opAt fn h))
    by_cases env : EnvEffectOp op
    · exact envOp_planA64 quiet pcOf running pending hw rel top facts guard fn (F.envLayout _ _ fn)
        (F.envConsts _) P allStart hop env notLea nl' mstep (D.step fn mstep) zone moves
    · exact localOp_planA64 quiet pcOf running pending hw rel top facts guard fn
        (F.layout _ _ fn) (by unfold NotEnvAt; rw [hop]; exact env) P allStart hop nl' mstep
        (D.step fn mstep) zone moves
  | rtCall _ hc' => rw [hc] at hc'; cases hc'
  | callFunc _ hop hth inb room _ =>
    obtain ⟨w, imm26, hb, hd, tgt, zone, next⟩ := F.callAt _ _ _ _ hop hth inb
    rw [← rel.match_.1] at hb tgt zone next
    exact callFunc_planA64 quiet pcOf running pending hw rel top facts allStart (F.flagless _) hop
      hth inb (by simpa [Arch.a64] using room) (D.callFunc _ _ _ _ hop)
      (by rw [D.next _ _ _ hop (by unfold DepthKeeping; simp)]; exact D.callFunc _ _ _ _ hop)
      (D.entry _) hb hd tgt zone next
  | callInd _ hop hfun inb room _ _ =>
    obtain ⟨hrA, w, hb, hd, zone, next⟩ := F.callIndAt _ _ _ _ hop
    rw [← rel.match_.1] at hb zone next
    exact callIndGen_planA64 quiet pcOf running pending hw rel top facts allStart (F.flagless _) hop
      hrA hfun inb (by simpa [Arch.a64] using room) (D.callInd _ _ _ _ hop)
      (by rw [D.next _ _ _ hop (by unfold DepthKeeping; simp)]; exact D.callInd _ _ _ _ hop)
      (D.entry _) hb hd zone next (F.funcEntry _ _ hfun)
  | tailFunc _ hop hth inb _ =>
    obtain ⟨w, imm26, hb, hd, tgt, zone⟩ := F.tailAt _ _ _ hop hth inb
    rw [← rel.match_.1] at hb tgt zone
    exact tailFunc_planA64 quiet pcOf running pending hw rel top facts allStart (F.flagless _) hop
      hth inb (D.tailFunc _ _ _ hop) (D.entry _) hb hd tgt zone
  | tailInd _ hop hfun inb _ _ =>
    obtain ⟨hrA, w, hb, hd, zone⟩ := F.tailIndAt _ _ _ hop
    rw [← rel.match_.1] at hb zone
    exact tailIndGen_planA64 quiet pcOf running pending hw rel top facts allStart (F.flagless _) hop
      hrA hfun inb (D.tailInd _ _ _ hop) (D.entry _) hb hd zone (F.funcEntry _ _ hfun)
  | xretTop _ hop hx frames ra =>
    obtain ⟨hrA, w, hb, hd, zone⟩ := F.tailIndAt _ _ _ hop
    rw [← rel.match_.1] at hb zone
    exact xretTop_planA64 quiet pcOf running pending rel hop hrA hx frames ra F.landing hb hd zone
      F.xretStub
  | ret _ hop hfr hsp hra _ =>
    obtain ⟨hb, notExtern, noReloc, noSite⟩ := F.retAt _ _ hop
    rw [← rel.match_.1] at hb notExtern noReloc noSite
    exact retNested_planA64 quiet pcOf running pending hw rel top allStart (F.flagless _) hop hfr
      hsp hra hb notExtern noReloc noSite
  | xret _ hop hx hfr hsp hra _ =>
    obtain ⟨hrA, w, hb, hd, zone⟩ := F.tailIndAt _ _ _ hop
    rw [← rel.match_.1] at hb zone
    exact xretNested_planA64 quiet pcOf running pending hw rel top allStart (F.flagless _) hop hrA
      hx hfr hsp hra hb hd zone F.xretStub
  | callXret _ hop hx hnone _ _ _ =>
    obtain ⟨hrA, w, hb, hd, zone, next⟩ := F.callIndAt _ _ _ _ hop
    rw [← rel.match_.1] at hb zone next
    exact callXretGen_planA64 quiet pcOf running pending hw rel top facts allStart (F.flagless _) hop
      hrA hx hnone (D.next _ _ _ hop (by unfold DepthKeeping; simp)) hb hd zone next F.xretStub
  | retTop _ hop frames ra =>
    obtain ⟨hb, notExtern, noReloc, noSite⟩ := F.retAt _ _ hop
    rw [← rel.match_.1] at hb notExtern noReloc noSite
    exact retTop_planA64 quiet pcOf running pending rel ra hop frames F.landing hb notExtern noReloc
      noSite
  | frameNop _ hop h0 =>
    rcases hop with hop | hop
    · exact absurd h0 (F.frame _ _ _ (.inl hop)).1.ne
    · exact absurd h0 (F.frame _ _ _ (.inr hop)).1.ne
  | frameEnter _ hop hf0 room post =>
    obtain ⟨hf, hsize⟩ := F.frame _ _ _ (.inl hop)
    obtain ⟨ws, hb, pos, hrun, zone, next⟩ := F.enter _ _ _ hop
    have ⟨flat, up⟩ := D.enter _ _ _ hop
    rw [← rel.match_.1] at hb zone next
    exact frameEnterGen_planA64 quiet pcOf running pending hw rel top facts hop hf (F.saved _) hsize
      room flat up (allStart _ _) hb pos hrun zone next
      (fun m' p => frameEnter_heapLimitA64 rel.sep room rel.stackTop p)
  | frameExit _ hop hf0 post =>
    obtain ⟨hf, hsize⟩ := F.frame _ _ _ (.inr hop)
    obtain ⟨ws, hb, pos, hrun, zone, next⟩ := F.exit _ _ _ hop
    have ⟨upHere, down⟩ := D.exit _ _ _ hop
    rw [← rel.match_.1] at hb zone next
    exact frameExitGen_planA64 quiet pcOf running pending hw rel top facts hop hf (F.saved _) hsize
      upHere down (allStart _ _) hb pos hrun zone next
  | trap _ hop =>
    have hb := F.trapAt _ _ hop
    rw [← rel.match_.1] at hb
    exact trap_planA64 quiet pcOf F.trapNoSite running hop hb
  | jumpTable running hop hd => rw [(guard.2.2.2.2 running).2.2 _ hop] at hd; cases hd

end BeamcProofs.Top

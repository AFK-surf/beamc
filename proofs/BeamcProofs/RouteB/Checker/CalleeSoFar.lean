import BeamcProofs.RouteB.Checker.Callee

/-! # CALLEE `own`: `SoFar` along the callee's own edges (LV)

`CalleeInv`'s second conjunct is `SoFar s (frameView (Up s t) t)`: what the callee has kept of its
caller `s`, seen through its frame phase. An own edge `t → t'` (no call, the frames kept) must keep
it, `Up` flips included (FrameEnter / FrameExit change the view). `soFar_keep` reduces that to what
the edge keeps between the two views `u = frameView (Up s t) t` and `u' = frameView (Up s t') t'`
(`EdgeKeeps`): `ctx`, the caller's live stack words, every caller root's representation at its
location seen from the callee, the process parts, the CSR homes and the stack bound. Each edge kind
supplies `EdgeKeeps` from its row (`own` row owners: LV walk step, V2 `cohAt_gcStep`, P3 `GcMach`,
C2 own-frame stack writes, V2 `CallGeo.ten` for the frame phase).
-/

namespace BeamcProofs.RouteB.Checker.CalleeSoFar

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.Callee

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}

/-- **What one step of the callee keeps of the caller-visible state**, between two views `u`, `u'`
of the callee (for caller `s`). -/
structure EdgeKeeps (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (s u u' : State W) :
    Prop where
  ctx : u'.m.regs arch.ctxReg = u.m.regs arch.ctxReg
  ctxAddr : u'.proc.ctxAddr = u.proc.ctxAddr
  stack : ∀ a, InStack arch s a → a % 8 = 0 →
    u'.m.mem.read64 (BitVec.ofNat 64 a) = u.m.mem.read64 (BitVec.ofNat 64 a) ∨
    Loc.slot (BitVec.ofNat 64 a) ∈ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true)
  roots : ∀ i x v, i ≤ s.frames.length → x ∈ rowAt prog s i →
    FullRepr (heapView arch prog u) (u.read (lvlLoc arch prog u 1 i x)) v →
    FullRepr (heapView arch prog u') (u'.read (lvlLoc arch prog u' 1 i x)) v
  procs : WordsKeep (heapView arch prog u) (heapView arch prog u') u.proc.mailbox u'.proc.mailbox ∧
    WordsKeep (heapView arch prog u) (heapView arch prog u') (u.proc.dict.map Prod.fst) (u'.proc.dict.map Prod.fst) ∧
    WordsKeep (heapView arch prog u) (heapView arch prog u') (u.proc.dict.map Prod.snd) (u'.proc.dict.map Prod.snd) ∧
    WordsKeep (heapView arch prog u) (heapView arch prog u') u.proc.peers u'.proc.peers
  csr : ∀ r ∈ arch.csrs, Loc.reg r ∉ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true) →
    homeCsr arch prog u' r = homeCsr arch prog u r
  slim : StackLim abi u u'

/-- **`SoFar` along an edge** that keeps the caller-visible state (`EdgeKeeps`). -/
theorem soFar_keep {s u u' : State W} (sf : SoFar arch abi prog s u)
    (k : EdgeKeeps arch abi prog s u u') : SoFar arch abi prog s u' where
  ctx := k.ctx.trans sf.ctx
  ctxAddr := k.ctxAddr.trans sf.ctxAddr
  stack := fun a ha h8 => by
    rcases k.stack a ha h8 with h | h
    · rw [h]; exact sf.stack a ha h8
    · exact .inr h
  roots := fun i x v hi hx hr => k.roots i x v hi hx (sf.roots i x v hi hx hr)
  procs := ⟨wordsKeep_trans sf.procs.1 k.procs.1, wordsKeep_trans sf.procs.2.1 k.procs.2.1,
    wordsKeep_trans sf.procs.2.2.1 k.procs.2.2.1, wordsKeep_trans sf.procs.2.2.2 k.procs.2.2.2⟩
  csr := fun r hr hnr => (k.csr r hr hnr).trans (sf.csr r hr hnr)
  slim := stackLim_trans sf.slim k.slim

/-- **`CalleeInv`'s `SoFar` conjunct along an own edge** (the views before and after, `Up` flips
included). -/
theorem soFar_own {Up : State W → State W → Bool} {s t t' : State W}
    (sf : SoFar arch abi prog s (frameView (Up s t) t))
    (k : EdgeKeeps arch abi prog s (frameView (Up s t) t) (frameView (Up s t') t')) :
    SoFar arch abi prog s (frameView (Up s t') t') :=
  soFar_keep sf k

end BeamcProofs.RouteB.Checker.CalleeSoFar

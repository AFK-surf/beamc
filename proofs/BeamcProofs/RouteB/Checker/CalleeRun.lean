import BeamcProofs.RouteB.Checker.Callee
import BeamcProofs.RouteB.Checker.CutWhole

/-!
# What a run has kept of its pending callers (CUT-P-CALLEE along the run; LV, with P1)

`Callee.CalleeObligations` asks its `own` field at **every** machine state of a callee and for
**every** successor. The walk's invariant holds at walk boundaries only (not inside a cold stub, a
resolver's call or propagation code), and its prophecies are one run's, so that field cannot be
given from it. On the whole program the callee's steps are steps of the same run: what the callee
has kept of its caller is carried in the stack relation, from one boundary to the next.

* `Kept s t`: `t` runs in the frame the call at `s` pushed and has kept `s` so far (`KeptSoFar`, seen
  with the callee's frame up or down: `upOf`, its SP away from the entry SP or not). It is
  `Callee.SoFar` without the CSRs: the checker asks that a CSR holds its entry word at the
  function's exits (`exit_ok`), not that its home does at every boundary, so at the return the walk
  gives them (`KeptSoFar.withCsr`);
* `KeptChain`: each pending call against the state of the frame above it (the next call, or the
  running state), with what was known at the moment of the call and is needed again at its return:
  `Site s` of the calling state, `At s' s` of its position in the frame called at `s'` (P1's
  `CalleeFrame`: the frames of the stack nested, the frame up, the areas separated; `AtCall`);
* `StackK`: `CutWhole.StackRel` with the chain. It is what `wholeChecked`'s `Stack` is to be.

`stackK_nil` / `_keep` / `_push` / `_pop` are its steps. What they leave to the walk, each at a
boundary of the run where the walk's invariant holds:
* `entry` (LV): the call edge gives `Kept`;
* `own` (LV): a walk step in the frame keeps `Kept` for the top pending call;
* `exit` (P1, `exit_geo` / `exit_callBack`): the return edge gives the call's `CallBack`;
* `call` (P1, `call_geo` / `soFar_callBack`): that `CallBack` keeps what the caller had kept of its
  own caller.
-/

namespace BeamcProofs.RouteB.Checker.CalleeRun

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.Callee
open BeamcProofs.RouteB.Checker.CutWhole

variable {World : Type}

/-- The frame the call at `s` pushes: back at the op after it, below the return address. -/
def frameOf (arch : MachEv.Arch) (s : MachEv.State World) : MachFrame :=
  ⟨s.func, s.m.pc + 1, s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush⟩

/-- The frame of the callee called at `s` is up at `t`: its SP is not the entry SP. -/
def upOf (arch : MachEv.Arch) (s t : MachEv.State World) : Bool :=
  decide (t.m.regs arch.spReg ≠ s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush)

/-- **What the callee has kept of its caller so far, the CSRs left out** (`Callee.SoFar`). -/
structure KeptSoFar (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (s t : MachEv.State World) : Prop where
  ctx : t.m.regs arch.ctxReg = s.m.regs arch.ctxReg
  ctxAddr : t.proc.ctxAddr = s.proc.ctxAddr
  stack : ∀ a, MachEv.InStack arch s a → a % 8 = 0 →
    t.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) ∨
    MachEv.Loc.slot (BitVec.ofNat 64 a) ∈
      MachEv.machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true)
  roots : ∀ i x v, i ≤ s.frames.length → x ∈ rowAt prog s i →
    FullRepr (MachEv.heapView arch prog s) (s.read (lvlLoc arch prog s 0 i x)) v →
    FullRepr (MachEv.heapView arch prog t) (t.read (lvlLoc arch prog t 1 i x)) v
  procs :
    MachEv.WordsKeep (MachEv.heapView arch prog s) (MachEv.heapView arch prog t)
      s.proc.mailbox t.proc.mailbox ∧
    MachEv.WordsKeep (MachEv.heapView arch prog s) (MachEv.heapView arch prog t)
      (s.proc.dict.map Prod.fst) (t.proc.dict.map Prod.fst) ∧
    MachEv.WordsKeep (MachEv.heapView arch prog s) (MachEv.heapView arch prog t)
      (s.proc.dict.map Prod.snd) (t.proc.dict.map Prod.snd) ∧
    MachEv.WordsKeep (MachEv.heapView arch prog s) (MachEv.heapView arch prog t)
      s.proc.peers t.proc.peers
  slim : StackLim abi s t

/-- `SoFar` keeps all of `KeptSoFar`. -/
theorem KeptSoFar.ofSoFar {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
    {s t : MachEv.State World} (h : SoFar arch abi prog s t) : KeptSoFar arch abi prog s t :=
  ⟨h.ctx, h.ctxAddr, h.stack, h.roots, h.procs, h.slim⟩

/-- `KeptSoFar` with the caller's non-root CSRs at their homes is `SoFar`. -/
theorem KeptSoFar.withCsr {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
    {s t : MachEv.State World} (h : KeptSoFar arch abi prog s t)
    (csr : ∀ r ∈ arch.csrs,
      MachEv.Loc.reg r ∉ MachEv.machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true) →
      homeCsr arch prog t r = s.m.regs r) : SoFar arch abi prog s t :=
  ⟨h.ctx, h.ctxAddr, h.stack, h.roots, h.procs, csr, h.slim⟩

/-- **`t` runs in the frame of the call at `s` and has kept its caller so far.** -/
structure Kept (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (s t : MachEv.State World) : Prop where
  frames : t.frames = frameOf arch s :: s.frames
  soFar : KeptSoFar arch abi prog s (frameView (upOf arch s t) t)

/-- **Every pending call is kept by the frame above it**, innermost first. -/
inductive KeptChain (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (Site : MachEv.State World → Prop) (At : MachEv.State World → MachEv.State World → Prop) :
    List (MachEv.State World) → MachEv.State World → Prop where
  | nil (t : MachEv.State World) : KeptChain arch abi prog Site At [] t
  | cons {s : MachEv.State World} {ss : List (MachEv.State World)} {t : MachEv.State World} :
      Kept arch abi prog s t → Site s → (∀ s' ∈ ss.head?, At s' s) →
      KeptChain arch abi prog Site At ss s → KeptChain arch abi prog Site At (s :: ss) t

/-- **The stack relation of the whole-program instance**, with what the run has kept of its
pending callers. -/
def StackK (P : WProg World) (mabi : MachEv.Abi) (row : MachEv.AbiRow)
    (Site : MachEv.State World → Prop) (At : MachEv.State World → MachEv.State World → Prop)
    (ks : List (Kont World))
    (σs : State World) (σt : MachEv.State World) : Prop :=
  StackW P mabi row ks σs σt ∧ KeptChain P.arch mabi P.prog Site At (ks.map Kont.call) σt

variable {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {ks : List (Kont World)}
  {σs σs' : State World} {σt σt' : MachEv.State World}
  {Site : MachEv.State World → Prop} {At : MachEv.State World → MachEv.State World → Prop}

/-- The top-level run has no pending call. -/
theorem stackK_nil (hs : σs.stack = []) (ht : σt.frames = []) : StackK P mabi row Site At [] σs σt :=
  ⟨stackW_nil hs ht, .nil _⟩

/-- **A step in the running frame** (`own`). -/
theorem stackK_keep (h : StackK P mabi row Site At ks σs σt) (hs : σs'.stack = σs.stack)
    (ht : σt'.frames = σt.frames)
    (own : ∀ s, Kept P.arch mabi P.prog s σt → Kept P.arch mabi P.prog s σt') :
    StackK P mabi row Site At ks σs' σt' := by
  refine ⟨stackW_keep h.1 hs ht, ?_⟩
  cases ks with
  | nil => exact .nil _
  | cons k ks =>
    cases h.2 with
    | cons top site at_ rest => exact .cons (own _ top) site at_ rest

/-- **A call** pushes its state (`entry`), with the facts of the call site. -/
theorem stackK_push {k : Kont World} (h : StackK P mabi row Site At ks σs σt) (hk : k.call = σt)
    (hs : σs'.stack = k.cont :: σs.stack) (resume : ResumeOk P mabi row k)
    (entry : Kept P.arch mabi P.prog σt σt') (site : Site σt)
    (at_ : ∀ s, Kept P.arch mabi P.prog s σt → At s σt) : StackK P mabi row Site At (k :: ks) σs' σt' := by
  subst hk
  refine ⟨?_, .cons entry site (fun s hs => ?_) h.2⟩
  swap
  · cases ks with
    | nil => simp at hs
    | cons k' ks =>
      simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hs
      subst hs
      cases h.2 with
      | cons top _ _ _ => exact at_ _ top
  have h1 := h.1
  unfold StackW at h1 ⊢
  rw [hs, entry.frames]
  exact .cons rfl rfl rfl rfl resume h1

/-- **A return** pops the innermost call: its `CallBack` (`exit`), and the caller, back at the op
after it, still keeps its own caller (`call`). -/
theorem stackK_pop {k : Kont World} (h : StackK P mabi row Site At (k :: ks) σs σt)
    (hs : σs.stack = k.cont :: σs'.stack)
    (exit : Kept P.arch mabi P.prog k.call σt → Site k.call →
      CallBack P.arch mabi P.prog row k.call σt' ∧ StackLim mabi k.call σt')
    (call : ∀ s, Kept P.arch mabi P.prog s k.call → Site s → At s k.call → Site k.call →
      CallBack P.arch mabi P.prog row k.call σt' →
      StackLim mabi k.call σt' → Kept P.arch mabi P.prog s σt') :
    TgtBack P mabi row k σt' ∧ ResumeOk P mabi row k ∧ StackK P mabi row Site At ks σs' σt' := by
  obtain ⟨h1, h2⟩ := h
  cases h2 with
  | cons top site at_ rest =>
    obtain ⟨cb, sl⟩ := exit top site
    unfold StackW at h1
    rw [top.frames, hs] at h1
    cases h1 with
    | cons _ _ hf _ resume below =>
      refine ⟨⟨⟨cb.func, cb.frames, cb.pc⟩, cb, sl⟩, resume, ?_, ?_⟩
      · unfold StackW
        rw [cb.frames]
        exact below
      · cases ks with
        | nil => exact .nil _
        | cons k' ks =>
          cases rest with
          | cons top' site' at' rest' =>
            exact .cons (call _ top' site' (at_ _ (by simp)) site cb sl) site' at' rest'

end BeamcProofs.RouteB.Checker.CalleeRun

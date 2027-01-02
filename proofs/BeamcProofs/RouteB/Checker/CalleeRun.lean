import BeamcProofs.RouteB.Checker.Callee
import BeamcProofs.RouteB.Checker.CutWhole
import BeamcProofs.RouteB.Checker.MacroBounds

/-!
# What a run has kept of its pending callers (CUT-P-CALLEE along the run; LV, with P1)

The walk's invariant holds at walk boundaries only (not inside a cold stub, a resolver's call or
propagation code), and its prophecies are one run's, so it gives no invariant at **every** machine state
of a callee and for **every** successor. On the whole program the callee's steps are steps of the same
run: what the callee has kept of its caller is carried in the stack relation, from one boundary to the next.

* `Kept s t`: `t` runs in the frame the call at `s` pushed and has kept `s` so far. It is `Callee.SoFar` without the
  CSRs, the ones that are roots of the caller's levels included: the checker asks that a CSR holds its entry word at
  the function's exits (`exit_ok`), not that its home does at every boundary (after a restore the register is right and
  its save slot stale), so what the CSRs hold is kept of the activation's entry words (`CutWhole.EntryCsr`), and at the
  return the walk gives the registers back at them. Nothing of `Kept` depends on whether the callee's frame is up;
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
* `call` (P1, `call_geo` / `kept_call`): that `CallBack` keeps what the caller had kept of its
  own caller, and gives the caller's entry words after it (`EntryBack`).
-/

namespace BeamcProofs.RouteB.Checker.CalleeRun

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (InStack)
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.Callee
open BeamcProofs.RouteB.Checker.CutWhole

variable {World : Type}

/-- The frame the call at `s` pushes: back at the op after it, below the return address. -/
def frameOf (arch : MachEv.Arch) (s : MachEv.State World) : MachFrame :=
  ⟨s.func, s.m.pc + 1, s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush⟩

/-- **`t` runs in the frame of the call at `s` and has kept its caller so far**, on the same stack (`lims`: every edge
keeps the stack's bounds, `CalleeFrame.stack_step`; without them `s`'s live stack, up to `s.stackTop`, could be any
range). `roots`: the roots of the caller's levels that are in the stack; those in a callee-saved register are
`CutWhole.EntryHalf.root`'s. -/
structure Kept (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (s t : MachEv.State World) : Prop where
  frames : t.frames = frameOf arch s :: s.frames
  ctx : t.m.regs arch.ctxReg = s.m.regs arch.ctxReg
  ctxAddr : t.proc.ctxAddr = s.proc.ctxAddr
  stack : ∀ a, InStack arch s a → a % 8 = 0 →
    t.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) ∨
    MachEv.Loc.slot (BitVec.ofNat 64 a) ∈ MachEv.machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true)
  roots : ∀ i x v b, i ≤ s.frames.length → x ∈ rowAt prog s i → lvlLoc arch prog s 0 i x = .slot b →
    FullRepr (MachEv.heapView arch prog s) (s.m.mem.read64 b) v →
    FullRepr (MachEv.heapView arch prog t) (t.m.mem.read64 b) v
  procs : MachEv.WordsKeep (MachEv.heapView arch prog s) (MachEv.heapView arch prog t) s.proc.mailbox t.proc.mailbox ∧
    MachEv.WordsKeep (MachEv.heapView arch prog s) (MachEv.heapView arch prog t) (s.proc.dict.map Prod.fst)
      (t.proc.dict.map Prod.fst) ∧
    MachEv.WordsKeep (MachEv.heapView arch prog s) (MachEv.heapView arch prog t) (s.proc.dict.map Prod.snd)
      (t.proc.dict.map Prod.snd) ∧
    MachEv.WordsKeep (MachEv.heapView arch prog s) (MachEv.heapView arch prog t) s.proc.peers t.proc.peers
  slim : StackLim abi s t
  lims : t.stackTop = s.stackTop ∧ t.stackLo = s.stackLo

/-- **The entry words across what brought `t` to `t'`** in the activation called at `s`: where the words at the CSRs'
homes were the entry words at `t`, they are at `t'` (`CalleeKept.entry_back`). -/
def EntryBack (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (s t t' : MachEv.State World) : Prop :=
  ∀ eC, EntryHalf arch abi prog eC s t → (∀ r ∈ arch.csrs, homeCsr arch prog t r = eC r) →
    EntryHalf arch abi prog (homeCsr arch prog t') s t'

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
def StackK (P : WProg World) (mabi : MachEv.Abi) (R : WRun P mabi) (row : MachEv.AbiRow)
    (Site : MachEv.State World → Prop) (At : MachEv.State World → MachEv.State World → Prop)
    (ks : List (Kont World))
    (σs : State World) (σt : MachEv.State World) : Prop :=
  StackW P mabi R row ks σs σt ∧ KeptChain P.arch mabi P.prog Site At (ks.map Kont.call) σt ∧
    ∀ K ∈ ks, (K.cont.callHandler.isSome = true → MacroBounds.LocalCheckOrLabel P K.call.func K.call.m.pc) ∧
      (K.cont.callHandler = none → ¬ MacroBounds.LocalCheckOrLabel P K.call.func K.call.m.pc)

variable {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi} {row : MachEv.AbiRow} {ks : List (Kont World)}
  {σs σs' : State World} {σt σt' : MachEv.State World}
  {Site : MachEv.State World → Prop} {At : MachEv.State World → MachEv.State World → Prop}

/-- The top-level run has no pending call. -/
theorem stackK_nil (hs : σs.stack = []) (ht : σt.frames = []) : StackK P mabi R row Site At [] σs σt :=
  ⟨stackW_nil hs ht, .nil _, fun _ h => absurd h List.not_mem_nil⟩

/-- **A step in the running frame** (`own`; the caller is at a call site, `Site`). -/
theorem stackK_keep (h : StackK P mabi R row Site At ks σs σt) (hs : σs'.stack = σs.stack)
    (ht : σt'.frames = σt.frames)
    (own : ∀ s, Site s → Kept P.arch mabi P.prog s σt → Kept P.arch mabi P.prog s σt') :
    StackK P mabi R row Site At ks σs' σt' := by
  refine ⟨stackW_keep h.1 hs ht, ?_, h.2.2⟩
  cases ks with
  | nil => exact .nil _
  | cons k ks =>
    cases h.2.1 with
    | cons top site at_ rest => exact .cons (own _ site top) site at_ rest

/-- **A call** pushes its state (`entry`), with the facts of the call site. -/
theorem stackK_push {k : Kont World} (h : StackK P mabi R row Site At ks σs σt) (hk : k.call = σt)
    (hs : σs'.stack = k.cont :: σs.stack) (resume : ResumeOk P mabi R row k)
    (entry : Kept P.arch mabi P.prog σt σt') (site : Site σt)
    (at_ : ∀ s, Site s → Kept P.arch mabi P.prog s σt → At s σt)
    (hno : (k.cont.callHandler.isSome = true → MacroBounds.LocalCheckOrLabel P k.call.func k.call.m.pc) ∧
      (k.cont.callHandler = none → ¬ MacroBounds.LocalCheckOrLabel P k.call.func k.call.m.pc)) :
    StackK P mabi R row Site At (k :: ks) σs' σt' := by
  subst hk
  refine ⟨?_, .cons entry site (fun s hs => ?_) h.2.1, fun K hK => by
    rcases List.mem_cons.mp hK with rfl | hK
    · exact hno
    · exact h.2.2 K hK⟩
  swap
  · cases ks with
    | nil => simp at hs
    | cons k' ks =>
      simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hs
      subst hs
      cases h.2.1 with
      | cons top site _ _ => exact at_ _ site top
  have h1 := h.1
  unfold StackW at h1 ⊢
  rw [hs, entry.frames]
  exact .cons rfl rfl rfl rfl resume h1

/-- **A return** pops the innermost call: its `CallBack` (`exit`), and the caller, back at the op
after it, still keeps its own caller (`call`). -/
theorem stackK_pop {k : Kont World} (h : StackK P mabi R row Site At (k :: ks) σs σt)
    (hs : σs.stack = k.cont :: σs'.stack) (lims : σt'.stackTop = σt.stackTop ∧ σt'.stackLo = σt.stackLo)
    (exit : Kept P.arch mabi P.prog k.call σt → Site k.call →
      CallBack P.arch mabi P.prog row k.call σt' ∧ StackLim mabi k.call σt')
    (call : ∀ s, Kept P.arch mabi P.prog s k.call → Site s → At s k.call → Site k.call →
      CallBack P.arch mabi P.prog row k.call σt' →
      StackLim mabi k.call σt' → σt'.stackTop = k.call.stackTop ∧ σt'.stackLo = k.call.stackLo →
        Kept P.arch mabi P.prog s σt' ∧ EntryBack P.arch mabi P.prog s k.call σt') :
    TgtBack P mabi row k σt' ∧ ResumeOk P mabi R row k ∧ StackK P mabi R row Site At ks σs' σt' ∧
      (EntryCsr P mabi k.entryCsr ks k.call → EntryCsr P mabi (homeCsr P.arch P.prog σt') ks σt') := by
  obtain ⟨h1, h2, hno⟩ := h
  cases h2 with
  | cons top site at_ rest =>
    obtain ⟨cb, sl⟩ := exit top site
    unfold StackW at h1
    rw [top.frames, hs] at h1
    cases h1 with
    | cons _ _ hf _ resume below =>
      refine ⟨⟨⟨cb.func, cb.frames, cb.pc⟩, cb, sl⟩, resume, ⟨?_, ?_, fun K hK => hno K (List.mem_cons_of_mem _ hK)⟩, ?_⟩
      · unfold StackW
        rw [cb.frames]
        exact below
      · cases ks with
        | nil => exact .nil _
        | cons k' ks =>
          cases rest with
          | cons top' site' at' rest' =>
            exact .cons (call _ top' site' (at_ _ (by simp)) site cb sl
              ⟨lims.1.trans top.lims.1, lims.2.trans top.lims.2⟩).1 site' at' rest'
      · cases ks with
        | nil => exact fun _ => trivial
        | cons k' ks =>
          cases rest with
          | cons top' site' at' rest' =>
            exact fun ent => ⟨(call _ top' site' (at_ _ (by simp)) site cb sl
              ⟨lims.1.trans top.lims.1, lims.2.trans top.lims.2⟩).2 _ ent.1 resume.2.2.1, ent.2⟩

end BeamcProofs.RouteB.Checker.CalleeRun

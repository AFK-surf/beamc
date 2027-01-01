import BeamcProofs.CertCheck.WorldAhead

/-!
# A runtime call keeps the machine some messages ahead (CUT-WORLD-AHEAD; Front C)

`Ahead.row`: one lemma for every row of the ABI table that does not move the mailbox itself. Such a row
does its own effect, then fetches (`RowSat`'s arrivals): the fetched messages join `pending`. What its own
effect did to the two worlds is `EffectAhead`: nothing on either side, or one builtin call or send on each side
(`Runtime.Apart.builtin`). `RowSem.holds_world` reads off the machine side of it.

Not covered: the receive rows. No admitted row is one.
-/

namespace BeamcProofs.CertCheck.WorldAhead

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.MailboxW (MsgRepr)
open BeamcProofs.Sim.MachEv (Arch Abi Prog AbiRow RowSat RowSem WordsKeep XExtraSep heapView ArgsRepr
  F0BifCall resolveMfa resolveUnwrapped resolveLocal xWord)

variable {World : Type}

/-! ## A mailbox is its words and the rest -/

/-- `MailboxW.ctl` of the source's mailbox. -/
def ctlOf (mb : Mailbox) :
    List (Nat × Bool) × Nat × Nat × Nat × Nat × Option (Nat × Bool) × List ReceiveMarker ×
      Option Nat :=
  (mb.messages.map fun m => (m.id, m.priority), mb.nextMessage, mb.nextMarker, mb.priorityCursor,
    mb.ordinaryCursor, mb.peeked.map fun m => (m.id, m.priority), mb.markers, mb.since)

theorem msgs_iff {h : HeapView} : ∀ {ws : List MsgW} {ms : List Message},
    List.Forall₂ (MsgRepr h) ws ms ↔
      (ws.map fun m => (m.id, m.priority)) = (ms.map fun m => (m.id, m.priority)) ∧
        List.Forall₂ (FullRepr h) (ws.map (·.word)) (ms.map (·.value))
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | w :: ws, m :: ms => by
    simp only [List.forall₂_cons, List.map_cons, List.cons.injEq, Prod.mk.injEq, msgs_iff (ws := ws),
      MailboxW.MsgRepr]
    tauto

theorem MboxRepr.iff {h : HeapView} {mbw : MailboxW} {mb : Mailbox} :
    MboxRepr h mbw mb ↔
      mbw.ctl = ctlOf mb ∧ List.Forall₂ (FullRepr h) mbw.words (mb.messages.map (·.value)) := by
  constructor
  · rintro ⟨m, a, b, c, d, e, f, g⟩
    obtain ⟨m1, m2⟩ := msgs_iff.mp m
    exact ⟨by simp only [MailboxW.ctl, ctlOf, m1, a, b, c, d, e, f, g], m2⟩
  · rintro ⟨c, w⟩
    simp only [MailboxW.ctl, ctlOf, Prod.mk.injEq] at c
    obtain ⟨m1, a, b, c, d, e, f, g⟩ := c
    exact ⟨msgs_iff.mpr ⟨m1, w⟩, a, b, c, d, e, f, g⟩

theorem enqueue_ctl {mbw : MailboxW} {mb : Mailbox} (c : mbw.ctl = ctlOf mb) (p : Bool) (w : BitVec 64)
    (v : FullVal) : (mbw.enqueue p w).ctl = ctlOf (mb.enqueue p v) := by
  simp only [MailboxW.ctl, ctlOf, Prod.mk.injEq] at c
  obtain ⟨m1, a, b, c, d, e, f, g⟩ := c
  cases p <;> simp [MailboxW.ctl, ctlOf, MailboxW.enqueue, Mailbox.enqueue, m1, a, b, c, d, e, f, g]

theorem arrive_ctl {h : HeapView} : ∀ {msgs : List (Bool × FullVal)} {ws : List (BitVec 64)}
    {mbw : MailboxW} {mb : Mailbox}, List.Forall₂ (FullRepr h) ws (msgs.map (·.2)) →
      mbw.ctl = ctlOf mb → (mbw.arrive ws (msgs.map (·.1))).ctl = ctlOf (enqueueAll mb msgs)
  | [], _, _, _, r, c => by cases r; exact c
  | (p, v) :: msgs, _, _, _, r, c => by
    cases r with
    | @cons w _ ws _ _ rest => exact arrive_ctl (msgs := msgs) rest (enqueue_ctl c p w v)

theorem enqueueAll_values : ∀ (msgs : List (Bool × FullVal)) (mb : Mailbox),
    (enqueueAll mb msgs).messages.map (·.value) = mb.messages.map (·.value) ++ msgs.map (·.2)
  | [], mb => by simp [enqueueAll]
  | (p, v) :: msgs, mb => by
    have ih := enqueueAll_values msgs (mb.enqueue p v)
    simp only [enqueueAll, List.foldl_cons] at ih ⊢
    rw [ih]
    simp [Mailbox.enqueue]

/-- What a call kept, then the arrivals. The F0 route has the same step inline (`RedsCold`, `ColdCollect`,
`MakeFun`), on the values alone. -/
theorem MboxRepr.arrive {h h' : HeapView} {mbw mbw' : MailboxW} {mb : Mailbox}
    {msgs : List (Bool × FullVal)} (r : MboxRepr h mbw mb) (keep : WordsKeep h h' mbw.words mbw'.words)
    (new : ArgsRepr h' (mbw'.words.drop mbw.words.length) (msgs.map (·.2)))
    (ctl : mbw'.ctl = (mbw.arrive (mbw'.words.drop mbw.words.length) (msgs.map (·.1))).ctl) :
    MboxRepr h' mbw' (enqueueAll mb msgs) := by
  obtain ⟨c, vals⟩ := MboxRepr.iff.mp r
  refine MboxRepr.iff.mpr ⟨ctl.trans (arrive_ctl new c), ?_⟩
  obtain ⟨len, kept⟩ := keep
  rw [enqueueAll_values, ← List.take_append_drop mbw.words.length mbw'.words]
  refine List.rel_append ?_ new
  have lenT : (mbw'.words.take mbw.words.length).length = mbw.words.length := by
    rw [List.length_take]; omega
  refine List.forall₂_iff_get.mpr ⟨by rw [lenT]; exact (List.forall₂_iff_get.mp vals).1, fun i h1 h2 => ?_⟩
  have h1' : i < mbw.words.length := by rw [← lenT]; exact h1
  have repr := (List.forall₂_iff_get.mp vals).2 i h1' h2
  obtain ⟨w', hw', repr'⟩ := kept i _ _ (List.getElem?_eq_getElem h1') repr
  have hi : i < mbw'.words.length := by omega
  rw [List.getElem?_eq_getElem hi] at hw'
  cases hw'
  simpa only [List.get_eq_getElem, List.getElem_take] using repr'

/-! ## The row's own effect on the two worlds -/

/-- **What a call did to the two worlds before it fetched**, the machine's from `w` to `w₁`: nothing on either
side, or one and the same builtin call or send on each. The source fetches nothing. -/
structure EffectAhead (runtime : Runtime World) (commutes : Nat → Nat → Nat → Prop)
    (pid : EntityId) (σs σs' : State World) (w w₁ : World) : Prop where
  samePid : σs'.process.pid = σs.process.pid
  mailbox : σs'.process.mailbox = σs.process.mailbox
  world : (w₁ = w ∧ σs'.process.world = σs.process.world) ∨
    (∃ callerMod modAtom funAtom args, commutes modAtom funAtom args.length ∧
      σs'.process.world = (runtime.bifStep σs.process.world callerMod modAtom funAtom args).2.1 ∧
      w₁ = (runtime.bifStep w callerMod modAtom funAtom args).2.1) ∨
    ∃ destination message, σs'.process.world = (runtime.send σs.process.world pid destination message).2 ∧
      w₁ = (runtime.send w pid destination message).2

theorem EffectAhead.apart {runtime : Runtime World} {commutes : Nat → Nat → Nat → Prop}
    {pid : EntityId} {σs σs' : State World} {w w₁ : World}
    (e : EffectAhead runtime commutes pid σs σs' w w₁) {pending : List (Bool × FullVal)}
    (f : runtime.Apart pid commutes σs.process.world pending w) :
    runtime.Apart pid commutes σs'.process.world pending w₁ := by
  rcases e.world with ⟨rfl, hs⟩ | ⟨callerMod, modAtom, funAtom, args, adm, hs, rfl⟩ | ⟨_, _, hs, rfl⟩
  · rw [hs]; exact f
  · rw [hs]; exact .builtin callerMod _ _ _ adm f
  · rw [hs]; exact .send _ _ f

/-- **A runtime call keeps the machine some messages ahead**, for every row that does not move the mailbox
itself. `own` is the row's own effect; `guard` is
needed only by a row that touches the overflow buffer. -/
theorem Ahead.row {runtime : Runtime World} {arch : Arch} {abi : Abi} {prog : Prog}
    {signals : Runtime World → World → EntityId → List (Bool × FullVal) → Option FullVal → World → Prop}
    (sig : ∀ {w pid msgs exit w'}, signals runtime w pid msgs exit w' → runtime.Fetches pid w msgs exit w')
    {σs σs' : State World} {row : AbiRow} {σt σt' : MachEv.State World} {tr : Trace}
    (ahead : Ahead runtime arch prog σs σt) (sat : RowSat arch abi prog runtime signals row σt tr σt')
    (plain : row.sem.ownsMailbox = false) (guard : row.TouchesBuf abi σt.m → XExtraSep abi prog σt)
    (alive : σt.proc.pendingExit = none)
    (own : ∀ w₁, RowSem.holds arch abi prog runtime row.sem σt tr w₁ σt' →
      EffectAhead runtime prog.f0Adm σt.proc.pid σs σs' σt.proc.world w₁) :
    Ahead runtime arch prog σs' σt' := by
  obtain ⟨pid, pending, f, mbox⟩ := ahead
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, heap, w₁, holds, arr, ⟨pidT, -, exits⟩, -⟩ := sat
  have alive' := exits alive
  have eff := own w₁ holds
  -- The words the call kept.
  have keep : WordsKeep (heapView arch prog σt) (heapView arch prog σt') σt.proc.mailbox σt'.proc.mailbox := by
    split at heap
    · exact (heap.1 guard).2.1
    · obtain ⟨-, -, repr, -, -, take, -⟩ := heap
      have take := take plain
      refine ⟨?_, fun i w v hi hv => ⟨w, ?_, (repr guard).1 w v hv⟩⟩
      · have := congrArg List.length take
        rw [List.length_take] at this; omega
      · rw [← take, List.getElem?_take] at hi
        split at hi
        · exact hi
        · cases hi
  -- The arrivals.
  have arrived : ∃ msgs, runtime.Fetches σt.proc.pid w₁ msgs none σt'.proc.world ∧
      ArgsRepr (heapView arch prog σt') (σt'.proc.mailbox.drop σt.proc.mailbox.length) (msgs.map (·.2)) ∧
      σt'.proc.mbox.ctl = (σt.proc.mbox.arrive (σt'.proc.mailbox.drop σt.proc.mailbox.length)
        (msgs.map (·.1))).ctl := by
    split at arr
    · obtain ⟨msgs, exit, hf, new, -, ctl, pend⟩ := arr
      rw [alive', alive] at pend
      have hexit : exit = none := by simpa using pend.symm
      subst hexit
      exact ⟨msgs, sig hf, new, ctl⟩
    · obtain ⟨hw, rest⟩ := arr
      obtain ⟨hm, hc, -⟩ := rest plain
      refine ⟨[], by rw [hw]; exact .done _, ?_, ?_⟩
      · rw [hm, List.drop_length]; exact .nil
      · rw [hm, List.drop_length, hc]; rfl
  obtain ⟨msgs, fm, new, ctl⟩ := arrived
  refine ⟨by rw [eff.samePid, pidT, pid], pending ++ msgs, ?_, ?_⟩
  · rw [pidT]; exact fm.apart (eff.apart f)
  · rw [eff.mailbox, enqueueAll_append]
    exact mbox.arrive keep new ctl

/-! ## The machine side of `EffectAhead`, read off the row -/

/-- **The one builtin call `modAtom:funAtom/arity` a row made** from `s`: its arguments are the values of the words
`argWord`, and it answered `outcome`, with the row's world `w₁` and trace `tr`. The gate ran it (`F0BifCall`): by
name, or by an argument row, of which `fetch_commutes` is not claimed (`Runtime.F0FetchApart`): that the name is
an `F0Builtin` is the call site's fact, from its checker. -/
def BifCalled (arch : Arch) (prog : Prog) (runtime : Runtime World) (s : MachEv.State World) (tr : Trace)
    (w₁ : World) (argWord : Nat → BitVec 64) (modAtom funAtom arity : Nat) : Prop :=
  ∃ args outcome, args.length = arity ∧ F0BifCall prog s.proc.pid modAtom funAtom args ∧
    ArgsRepr (heapView arch prog s) ((List.range arity).map argWord) args ∧
    runtime.bifStep s.proc.world (prog.modAtom s.func) modAtom funAtom args = (outcome, w₁, tr)

/-- **The words that name a resolver call's `M:F/A`**, by row: the packed word (`ApplyMfaPacked`), the two atom
terms and the arity (`ApplyMfa`), the export fun (`ApplyFun`). -/
def MfaNamed (arch : Arch) (prog : Prog) (s : MachEv.State World) (modAtom funAtom arity : Nat) : RowSem → Prop
  | .applyMfa (.packed unpack) _ => unpack (arch.arg s.m 1) = some (modAtom, funAtom, arity)
  | .applyMfa .terms _ =>
    FullRepr (heapView arch prog s) (arch.arg s.m 1) (.atom modAtom) ∧
      FullRepr (heapView arch prog s) (arch.arg s.m 2) (.atom funAtom) ∧ (arch.arg s.m 3).toNat = arity
  | .applyFun _ =>
    ∃ caps, FullRepr (heapView arch prog s) (arch.arg s.m 1) (.fn (.exported modAtom funAtom arity) caps) ∧
      (arch.arg s.m 2).toNat = arity
  | _ => False

/-- The resolver's own effect on the world: none, or one admitted builtin call on the x registers. -/
theorem resolveMfa_world {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime World}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s s' : MachEv.State World} {tr : Trace} {w₁ : World}
    {modAtom funAtom arity : Nat}
    (h : resolveMfa arch abi prog runtime exportOf s tr w₁ s' modAtom funAtom arity) :
    w₁ = s.proc.world ∨ BifCalled arch prog runtime s tr w₁ (fun i => xWord abi s i) modAtom funAtom arity := by
  obtain ⟨-, -, h⟩ := h
  split at h
  · obtain ⟨vals, outcome, repr, adm, step, -⟩ := h
    exact .inr ⟨vals, outcome, by simpa using (List.Forall₂.length_eq repr).symm, adm, repr, step⟩
  · split at h
    · exact .inl h.2.1
    · exact .inl h.2.1

/-- The same of the call `erlang:apply/2,3` unwraps to: its arguments are the elements of the list it was given. -/
theorem resolveUnwrapped_world {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime World}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s s' : MachEv.State World} {tr : Trace} {w₁ : World}
    {u : Unwrapped} (h : resolveUnwrapped arch abi prog runtime exportOf s tr w₁ s' u) :
    w₁ = s.proc.world ∨ ∃ m f xs evs cost, u = .call m f xs evs cost ∧ F0BifCall prog s.proc.pid m f xs ∧
      ∃ outcome, runtime.bifStep s.proc.world (prog.modAtom s.func) m f xs = (outcome, w₁, tr) := by
  cases u with
  | call m f xs evs cost =>
    obtain ⟨-, -, h⟩ := h
    split at h
    · obtain ⟨outcome, adm, step, -⟩ := h
      exact .inr ⟨m, f, xs, evs, cost, rfl, adm, outcome, step⟩
    · split at h
      · exact .inl h.2.1
      · exact .inl h.2.1
  | localFun fv m index arity caps xs evs cost =>
    simp only [resolveUnwrapped, resolveLocal] at h
    split at h
    · split at h
      · exact .inl h.2.1
      · exact .inl h.2.1
    · exact .inl h.2.1
  | raise e evs cost => exact .inl h.2.1

/-- **A row's own effect on the world**, `Send` and the receive rows apart: none, or one admitted builtin call.
With `FetchLocal` for the source's answer, the second case is the machine side of `EffectAhead`'s. -/
theorem holds_world {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime World} {sem : RowSem}
    {s s' : MachEv.State World} {tr : Trace} {w₁ : World}
    (h : RowSem.holds arch abi prog runtime sem s tr w₁ s') (plain : sem.ownsMailbox = false)
    (notSend : sem ≠ .send) :
    w₁ = s.proc.world ∨
      -- `CallBifDirect`: the key names the builtin, the arguments are the C argument registers after it.
      (∃ modAtom funAtom arity, prog.bifOfKey (arch.arg s.m 1).toNat = some (modAtom, funAtom, arity) ∧
        BifCalled arch prog runtime s tr w₁ (fun i => arch.arg s.m (2 + i)) modAtom funAtom arity) ∨
      -- The resolver (`ApplyMfaPacked`, `ApplyMfa`): the x registers.
      (∃ modAtom funAtom arity, MfaNamed arch prog s modAtom funAtom arity sem ∧
        BifCalled arch prog runtime s tr w₁ (fun i => xWord abi s i) modAtom funAtom arity) ∨
      -- `ApplyMfa` of `erlang:apply/2,3`, `ApplyFun` of an export: the builtin it unwraps to, on the elements of the
      -- argument list (of any other name, the call itself).
      ∃ modAtom funAtom arity vals m f xs evs cost outcome, MfaNamed arch prog s modAtom funAtom arity sem ∧
        ArgsRepr (heapView arch prog s) ((List.range arity).map (fun i => xWord abi s i)) vals ∧
        unwrapApplyBy prog.isApply modAtom funAtom vals = .call m f xs evs cost ∧
        F0BifCall prog s.proc.pid m f xs ∧
        runtime.bifStep s.proc.world (prog.modAtom s.func) m f xs = (outcome, w₁, tr) := by
  cases sem with
  | yield => exact .inl h.2
  | raise => exact .inl h.2.1
  | grow => exact .inl h.2.1
  | makeFun => exact .inl h.2.1
  | gcAlloc => exact .inl h.2.1
  | termCmp => exact .inl h.2.1
  | arith op => exact .inl h.2.1
  | prim => exact .inl h.2.1
  | bifDirect =>
    obtain ⟨modAtom, funAtom, arity, vals, outcome, key, -, adm, repr, step, -⟩ := h
    exact .inr (.inl ⟨modAtom, funAtom, arity, key, vals, outcome,
      by simpa using (List.Forall₂.length_eq repr).symm, adm, repr, step⟩)
  | applyMfa src exportOf =>
    cases src with
    | packed unpack =>
      obtain ⟨m, f, a, named, h⟩ := h
      split at h
      · exact (resolveMfa_world h).imp id fun c => .inr (.inl ⟨m, f, a, named, c⟩)
      · exact .inl h.2.1
    | terms =>
      obtain ⟨vm, vf, rm, rf, h⟩ := h
      split at h
      · split at h
        · split at h
          · obtain ⟨-, vals, repr, h⟩ := h
            rcases resolveUnwrapped_world h with h | ⟨m, f, xs, evs, cost, un, adm, outcome, step⟩
            · exact .inl h
            · exact .inr (.inr (.inr ⟨_, _, _, vals, m, f, xs, evs, cost, outcome, ⟨rm, rf, rfl⟩, repr, un, adm, step⟩))
          · exact (resolveMfa_world h.2).imp id fun c => .inr (.inl ⟨_, _, _, ⟨rm, rf, rfl⟩, c⟩)
        · exact .inl h.2.1
      · exact .inl h.2.1
  | applyFun exportOf =>
    obtain ⟨fv, vals, rfun, len, -, repr, h⟩ := h
    split at h
    · simp only [resolveLocal] at h
      split at h
      · split at h
        · exact .inl h.2.1
        · exact .inl h.2.1
      · exact .inl h.2.1
    · split at h
      · rename_i eq
        rcases resolveUnwrapped_world h.2 with h | ⟨m, f, xs, evs, cost, un, adm, outcome, step⟩
        · exact .inl h
        · exact .inr (.inr (.inr ⟨_, _, _, vals, m, f, xs, evs, cost, outcome, ⟨_, rfun, len.trans eq.symm⟩,
            eq.symm ▸ repr, un, adm, step⟩))
      · exact .inl h.2.1
    · exact h.elim
    · exact .inl h.2.1
  | send => exact absurd rfl notSend
  | recvPeek => cases plain
  | recvNext => cases plain
  | recvRemove => cases plain
  | recvWait => cases plain
  | unmodeled => exact h.elim

/-! ## Explicit `sync` catch-up for `!commutes` (`fetch_local: false`) rows (Wall 1 / A2) -/

/-- **Resetting `Apart` before a `!commutes` atomic BIF**: given `Runtime.Sync` and an explicit
source-side silent `SyncStep` (Fable's 3 TCB clauses in `Spec/FetchApart.lean`), the source catches
up from `w` to the machine's world `w'` (with `Trace = []`, enqueuing `msgs` via `enqueueAll` to
preserve priority/ordinary lanes and arrival IDs), resetting the lead to `Apart.same w'` while
preserving `look` up to `msgs` and `fetchedExit`. -/
theorem effectAhead_sync {runtime : Runtime World} {pid : EntityId} {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (hsync : runtime.Sync pid commutes drainPrefix)
    {w w' : World} {msgs : List (Bool × FullVal)}
    (ha : runtime.Apart pid commutes w msgs w') :
    SyncStep runtime pid commutes drainPrefix w msgs w' ∧
      runtime.Apart pid commutes w' [] w' ∧
      runtime.look w pid = (runtime.look w' pid).map (fun (ms, next) => (msgs ++ ms, next)) ∧
      runtime.fetchedExit w' = runtime.fetchedExit w :=
  let h := hsync.sync ha
  ⟨.sync h, .same _, hsync.look_prefix h, hsync.exit_kept h⟩

/-- **`Ahead.row` after an explicit `SyncStep`** (`Wall 1 A2`, `f0SyncOnly` path): given a synced
source state `σsync` standing at the exact same world `σt.proc.world` (`pending = []`, matching
`σt.proc.mbox`), any call whose own effect runs identically on both sides (producing `w₁` from
`σt.proc.world`, without needing `commutes`) preserves `Ahead` after the row's arrivals. -/
theorem Ahead.row_sync {runtime : Runtime World} {arch : Arch} {abi : Abi} {prog : Prog}
    {signals : Runtime World → World → EntityId → List (Bool × FullVal) → Option FullVal → World → Prop}
    (sig : ∀ {w pid msgs exit w'}, signals runtime w pid msgs exit w' → runtime.Fetches pid w msgs exit w')
    {σsync σs' : State World} {row : AbiRow} {σt σt' : MachEv.State World} {tr : Trace}
    (samePid : σsync.process.pid = σt.proc.pid)
    (sameWorld : σsync.process.world = σt.proc.world)
    (mbox : MboxRepr (heapView arch prog σt) σt.proc.mbox σsync.process.mailbox)
    (sat : RowSat arch abi prog runtime signals row σt tr σt')
    (plain : row.sem.ownsMailbox = false) (guard : row.TouchesBuf abi σt.m → XExtraSep abi prog σt)
    (alive : σt.proc.pendingExit = none)
    (own : ∀ w₁, RowSem.holds arch abi prog runtime row.sem σt tr w₁ σt' →
      σs'.process.pid = σsync.process.pid ∧
        σs'.process.mailbox = σsync.process.mailbox ∧
        σs'.process.world = w₁) :
    Ahead runtime arch prog σs' σt' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, heap, w₁, holds, arr, ⟨pidT, -, exits⟩, -⟩ := sat
  have alive' := exits alive
  obtain ⟨spid, smb, sw⟩ := own w₁ holds
  have keep : WordsKeep (heapView arch prog σt) (heapView arch prog σt') σt.proc.mailbox σt'.proc.mailbox := by
    split at heap
    · exact (heap.1 guard).2.1
    · obtain ⟨-, -, repr, -, -, take, -⟩ := heap
      have take := take plain
      refine ⟨?_, fun i w v hi hv => ⟨w, ?_, (repr guard).1 w v hv⟩⟩
      · have := congrArg List.length take
        rw [List.length_take] at this; omega
      · rw [← take, List.getElem?_take] at hi
        split at hi
        · exact hi
        · cases hi
  have arrived : ∃ msgs, runtime.Fetches σt.proc.pid w₁ msgs none σt'.proc.world ∧
      ArgsRepr (heapView arch prog σt') (σt'.proc.mailbox.drop σt.proc.mailbox.length) (msgs.map (·.2)) ∧
      σt'.proc.mbox.ctl = (σt.proc.mbox.arrive (σt'.proc.mailbox.drop σt.proc.mailbox.length)
        (msgs.map (·.1))).ctl := by
    split at arr
    · obtain ⟨msgs, exit, hf, new, -, ctl, pend⟩ := arr
      rw [alive', alive] at pend
      have hexit : exit = none := by simpa using pend.symm
      subst hexit
      exact ⟨msgs, sig hf, new, ctl⟩
    · obtain ⟨hw, rest⟩ := arr
      obtain ⟨hm, hc, -⟩ := rest plain
      refine ⟨[], by rw [hw]; exact .done _, ?_, ?_⟩
      · rw [hm, List.drop_length]; exact .nil
      · rw [hm, List.drop_length, hc]; rfl
  obtain ⟨msgs, fm, new, ctl⟩ := arrived
  refine ⟨by rw [spid, pidT, samePid], msgs, ?_, ?_⟩
  · rw [sw, pidT]; simpa using fm.apart (.same w₁)
  · rw [smb]
    have hmb := mbox.arrive keep new ctl
    exact hmb

end BeamcProofs.CertCheck.WorldAhead

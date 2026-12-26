import BeamcProofs.CertCheck.WorldAheadRow

/-!
# A witness of `Ahead` with a message ahead (CUT-WORLD-AHEAD; Front C)

Under `Runtime.commuteWitness` (a message waits, and every builtin call changes the world) a run takes a
`Yield` that fetches the message, which the source has not seen, and then calls an admitted builtin that
returns, with that message still ahead (`ahead_witness`). Both calls go through `Ahead.row`, so its premises
hold together with `pending` not empty, and `FetchCommute` is used on two different worlds.
-/

namespace BeamcProofs.CertCheck.WorldAhead

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv

variable {W : Type}

/-- The state after a call that changes no register and no memory: the arrivals `ws` on their lanes, the world `w`. -/
def afterCall (prog : Prog) (s : MachEv.State W) (ws : List (BitVec 64)) (lanes : List Bool) (w : W) :
    MachEv.State W :=
  { s with
    m := { s.m with pc := s.m.pc + 1, flags := none, mulOverflow := none, xflags := none,
                    env := prog.consts s.func }
    proc := { s.proc with mbox := s.proc.mbox.arrive ws lanes, world := w } }

theorem arrive_words : ∀ (ws : List (BitVec 64)) (lanes : List Bool) (mb : MailboxW),
    ws.length = lanes.length → (mb.arrive ws lanes).words = mb.words ++ ws
  | [], _, mb, _ => by simp
  | _ :: _, [], _, h => by simp at h
  | w :: ws, l :: lanes, mb, h => by
    have ih := arrive_words ws lanes (mb.enqueue l w) (by simpa using h)
    simp only [MailboxW.arrive, List.zip_cons_cons, List.foldl_cons] at ih ⊢
    rw [ih]
    simp [MailboxW.words, MailboxW.enqueue]

/-- `afterCall` is a successor of the call, for any row that may collect and does not move the mailbox. -/
theorem afterCall_rowSat {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {mayExit : Bool} {writes : List CtxField} {sem : RowSem} {s : MachEv.State W} {tr : Trace} {w₁ w' : W}
    {ws : List (BitVec 64)} {msgs : List (Bool × FullVal)} (running : s.outcome = .running)
    (plain : sem.ownsMailbox = false) (repr : ArgsRepr (heapView arch prog s) ws (msgs.map (·.2)))
    (holds : RowSem.holds arch abi prog runtime sem s tr w₁ (afterCall prog s ws (msgs.map (·.1)) w'))
    (hf : runtime.Fetches s.proc.pid w₁ msgs none w') :
    RowSat arch abi prog runtime (fun runtime w pid msgs exit w' => runtime.Fetches pid w msgs exit w')
      (osBodyRow true mayExit writes (fun _ => 0) sem) s tr (afterCall prog s ws (msgs.map (·.1)) w') := by
  have hmail : (afterCall prog s ws (msgs.map (·.1)) w').proc.mailbox = s.proc.mailbox ++ ws :=
    arrive_words _ _ _ (by simpa using List.Forall₂.length_eq repr)
  have wk : ∀ (h : HeapView) (ws : List (BitVec 64)), WordsKeep h h ws ws :=
    fun _ _ => ⟨le_refl _, fun _ w _ hi hv => ⟨w, hi, hv⟩⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, running, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨fun _ h => absurd h List.not_mem_nil, ?_⟩
  refine ⟨fun _ _ _ => Or.inl rfl, ?_⟩
  refine ⟨fun _ _ _ _ => Or.inr (Or.inl rfl), ?_, ?_⟩
  · rw [if_pos (show (osBodyRow true mayExit writes (fun _ => 0) sem).collects = true from rfl)]
    refine ⟨fun _ => ⟨fun _ _ _ h => h, ?_, wk _ _, wk _ _, wk _ _, fun _ _ _ h => h⟩,
      fun _ => ⟨id, fun _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
    refine ⟨by rw [hmail]; simp, fun i w v hi hv => ⟨w, ?_, hv⟩⟩
    rw [hmail, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
    exact hi
  refine ⟨w₁, holds, ?_, ⟨rfl, Or.inl rfl, fun _ h => h⟩, id, fun _ => id, fun _ => id,
    fun _ _ _ _ => Or.inl rfl, fun h => h.1, id, id⟩
  rw [if_pos ⟨rfl, plain⟩]
  refine ⟨msgs, none, hf, ?_, ?_, ?_, ?_⟩
  · rw [hmail, List.drop_left]; exact repr
  · rw [hmail]; simp
  · rw [hmail, List.drop_left]; rfl
  · show s.proc.pendingExit = _
    cases s.proc.pendingExit <;> rfl

/-! ## The run -/

/-- The word of `nil`. -/
abbrev nilWord : BitVec 64 := BitVec.ofNat 64 termNil.toNat

/-- Every key is `erlang:monotonic_time/1`. -/
def progW : Prog where
  funcs := []
  consts _ := {}
  savedCsrMask _ := 0
  frameSize _ := 0
  funcAt _ := none
  xret := 1
  retAddr _ _ := 0
  entryRet := 7
  literals := .empty
  stackRoots _ _ := none
  modAtom _ := 0
  bifOfKey _ := some (0, 1, 1)
  atomName n := if n = 0 then "erlang" else "monotonic_time"
  bifFirst := fun _ _ _ => False
  nparams _ := 0

def pidW : EntityId := ⟨0, 0, 0, 0⟩

/-- The machine at the first call: a message waits, every register holds `nil`. -/
def machW (mem : Memory) : MachEv.State (Bool × Nat) where
  m := { pc := 0, regs := fun _ => nilWord, flags := none, mem := mem, env := {} }
  func := 0
  frames := []
  outcome := .running
  stackTop := 0
  stackLo := 0
  entered := true
  proc := {
    ctxAddr := 0, youngLo := 0, off := fun _ => none, bins := fun _ => none, excTrace := [], mbox := {}
    pid := pidW, dict := [], peers := [], pendingExit := none, liveX := 0, world := (true, 0) }

/-- The source: a message waits, `n` builtins called. -/
def srcW (n : Nat) : FullMachine.State (Bool × Nat) := FullMachine.State.initial ⟨0, 0⟩ ⟨pidW, 0, #[], {}, (true, n)⟩

/-- The rows of the two calls (`rowOf` of `CallRt Yield` and `CallBifDirect`). -/
def yieldRowW : AbiRow := osBodyRow true true [] (fun _ => 0) .yield
def bifRowW : AbiRow := osBodyRow true true excFields (fun _ => 0) .bifDirect

theorem rowsW {arch : Arch} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)} :
    (abiTable (W := W) arch thunkOf unpack exportOf).row (.rt .Yield) = yieldRowW ∧
      (abiTable (W := W) arch thunkOf unpack exportOf).row (.thunk .bifDirect) = bifRowW := ⟨rfl, rfl⟩

/-- **A `Yield` that fetches a message, then a builtin that returns, with the message still ahead.** -/
theorem ahead_witness (abi : Abi) (mem : Memory) :
    ∃ (σ₁ σ₂ : MachEv.State (Bool × Nat)) (tr : Trace),
      Ahead Runtime.commuteWitness Arch.x86 progW (srcW 0) (machW mem) ∧
      RowSat Arch.x86 abi progW Runtime.commuteWitness
        (fun runtime w pid msgs exit w' => runtime.Fetches pid w msgs exit w') yieldRowW (machW mem) [.evYield] σ₁ ∧
      Ahead Runtime.commuteWitness Arch.x86 progW (srcW 0) σ₁ ∧
      RowSat Arch.x86 abi progW Runtime.commuteWitness
        (fun runtime w pid msgs exit w' => runtime.Fetches pid w msgs exit w') bifRowW σ₁ tr σ₂ ∧
      Ahead Runtime.commuteWitness Arch.x86 progW (srcW 1) σ₂ ∧
      -- The message is in the machine's mailbox and not in the source's.
      σ₂.proc.mailbox = [nilWord] ∧ (srcW 1).process.mailbox.messages = [] := by
  let commutes : Nat → Nat → Nat → Prop :=
    fun m f a => F0Builtin (progW.atomName m) (progW.atomName f) a
  have fc : ∀ pid, Runtime.commuteWitness.FetchCommute pid commutes :=
    fun _ => Runtime.commuteWitness_fetchCommute
  have start : Ahead Runtime.commuteWitness Arch.x86 progW (srcW 0) (machW mem) :=
    Ahead.start rfl rfl ⟨.nil, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- The yield.
  let σ₁ := afterCall progW (machW mem) [nilWord] ([(false, FullVal.nil)].map (·.1)) (false, 0)
  have yield : RowSat Arch.x86 abi progW Runtime.commuteWitness
      (fun runtime w pid msgs exit w' => runtime.Fetches pid w msgs exit w') yieldRowW (machW mem) [.evYield] σ₁ :=
    afterCall_rowSat (w₁ := (true, 0)) rfl rfl (.cons fullRepr_nil .nil) ⟨rfl, rfl⟩
      (.fetch (msgs := []) (f := { messages := [(false, .nil)] }) ⟨rfl, rfl⟩ (fun _ => rfl) (.done _))
  have ahead₁ : Ahead Runtime.commuteWitness Arch.x86 progW (srcW 0) σ₁ :=
    Ahead.row (fun h => h) (fc _) start yield rfl
      (fun h => absurd h (AbiRow.not_touchesBuf (fun _ => rfl) (Nat.zero_le _))) rfl
      fun w₁ h => ⟨rfl, rfl, .inl ⟨h.2, rfl⟩⟩
  -- The builtin.
  let request := BifRequest.at Runtime.commuteWitness.atoms (progW.modAtom 0) 0 1 [.nil]
  let σ₂ := afterCall progW σ₁ [] (([] : List (Bool × FullVal)).map (·.1)) (false, 1)
  have call : RowSat Arch.x86 abi progW Runtime.commuteWitness
      (fun runtime w pid msgs exit w' => runtime.Fetches pid w msgs exit w') bifRowW σ₁
      [request.event (.returned .nil)] σ₂ :=
    afterCall_rowSat (w₁ := (false, 1)) rfl rfl .nil
      ⟨0, 1, 1, [.nil], .returned .nil, rfl, by decide, .inl (by decide), .cons fullRepr_nil .nil, rfl, fullRepr_nil⟩
      (.done _)
  have ahead₂ : Ahead Runtime.commuteWitness Arch.x86 progW (srcW 1) σ₂ :=
    Ahead.row (fun h => h) (fc _) ahead₁ call rfl
      (fun h => absurd h (AbiRow.not_touchesBuf (fun _ => rfl) (Nat.zero_le _))) rfl
      fun w₁ h => by
        obtain ⟨m, f, a, vals, outcome, key, -, -, repr, step, -⟩ := h
        cases key
        have len : vals.length = 1 := by simpa using (List.Forall₂.length_eq repr).symm
        refine ⟨rfl, rfl, .inr ⟨progW.modAtom σ₁.func, 0, 1, vals, ?_, rfl, by rw [step]⟩⟩
        show F0Builtin _ _ _
        rw [len]; decide
  exact ⟨σ₁, σ₂, _, start, yield, ahead₁, call, ahead₂, rfl, rfl⟩

end BeamcProofs.CertCheck.WorldAhead

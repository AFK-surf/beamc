import BeamcProofs.Sim.F0.Moves
import BeamcProofs.Sim.OffKeep

/-!
# Callers' CSR roots across a call and a return (rule 7, CSR roots; L1 12-14)

`MachEv.machRoots` reads a caller frame's `PhysReg` root through `frameLoc`: in the save slot of the
first younger frame that saved the register, else in the register (K2, `feat/k2-csr-roots`). A
collection inside a callee relocates the words at these locations. What makes that sound for the
caller is that the locations move with the frames and keep their words:

* **call + `FrameEnter`** (`read_enter`): caller frame `j` of the callee is frame `j - 1` of the
  caller, or its current row for `j = 0`, and each root location reads the same word. A CSR root the
  callee saves moves from the register into the callee's save slot, which `FrameEnterPost` fills
  with that register.
* **`FrameExit` + `Ret`** (`read_exitRet`): the converse. A CSR root in the callee's save slot moves
  back into the register `FrameExitPost` reloads from it.

So a root's word at the call is the root's word at the matching location of every state of the
callee, and the word the caller finds after the return is the one the callee's collections left
there (relocated): `CallBack.roots` for CSR roots.

Both lemmas are stated over `locVia`, `frameLoc` with the younger frames as a parameter
(`frameLoc s j base = locVia (youngerFrames s j) base`, `FLoc.at sp = locVia [] sp`), and the list
grows by the callee's own entry (`curFrame`: present once its frame is up).
-/

namespace BeamcProofs.Sim.MachEvFrameLoc

open BeamcProofs.Sim BeamcProofs.Sim.F0 MachEv

variable {W : Type} {arch : Arch} {prog : Prog}

/-- `frameLoc`'s location of `fl` with younger frames `L` (function, body SP) and base `base`. -/
def locVia (arch : Arch) (prog : Prog) (L : List (Nat × BitVec 64)) (base : BitVec 64) : FLoc → Loc
  | .slot off => .slot (base + BitVec.ofNat 64 off)
  | .reg r =>
    match L.findSome? (fun gb => saveSlot arch prog gb.1 gb.2 r) with
    | some a => .slot a
    | none => .reg r

theorem frameLoc_eq (s : State W) (j : Nat) (base : BitVec 64) (fl : FLoc) :
    frameLoc arch prog s j base fl = locVia arch prog (youngerFrames arch s j) base fl := by
  cases fl <;> rfl

theorem at_eq (sp : BitVec 64) (fl : FLoc) : fl.at sp = locVia arch prog [] sp fl := by
  cases fl <;> rfl

/-- The current activation's entry in `youngerFrames` (once its frame is up). -/
def curFrame (arch : Arch) (s : State W) : List (Nat × BitVec 64) :=
  if s.entered then [(s.func, s.m.regs arch.spReg)] else []

/-- A suspended frame's entry in `youngerFrames`. -/
def frameEntry (arch : Arch) (fr : MachFrame) : Nat × BitVec 64 :=
  (fr.func, fr.sp + BitVec.ofNat 64 arch.raPush)

/-- **The younger frames of the frame one further out**: pushing frame `fr` (the activation that
made the call) shifts the frames by one and adds the callee's own entry. -/
theorem youngerFrames_push {s s' : State W} {fr : MachFrame} (frs : s'.frames = fr :: s.frames)
    (ent : s.entered = true) (func : s.func = fr.func)
    (sp : s.m.regs arch.spReg = fr.sp + BitVec.ofNat 64 arch.raPush) (j : Nat) :
    youngerFrames arch s' (j + 1) = youngerFrames arch s j ++ curFrame arch s' := by
  unfold youngerFrames curFrame
  rw [frs, List.take_succ_cons, List.reverse_cons, List.map_append, ent, if_pos rfl, func, sp]
  simp

theorem findSome?_append {α β : Type} (f : α → Option β) (l₁ l₂ : List α) :
    (l₁ ++ l₂).findSome? f = (l₁.findSome? f).or (l₂.findSome? f) := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, List.findSome?_cons]
    cases f a <;> simp [ih]

theorem locVia_append_slot {L L' : List (Nat × BitVec 64)} {base a : BitVec 64} {fl : FLoc}
    (h : locVia arch prog L base fl = .slot a) : locVia arch prog (L ++ L') base fl = .slot a := by
  cases fl with
  | slot off => exact h
  | reg r =>
    simp only [locVia] at h ⊢
    rw [findSome?_append]
    split at h
    · rename_i a' ha'
      rw [ha']; simpa using h
    · cases h

theorem locVia_reg_none {L : List (Nat × BitVec 64)} {base : BitVec 64} {r : Nat}
    (h : locVia arch prog L base (.reg r) = .reg r) :
    L.findSome? (fun gb => saveSlot arch prog gb.1 gb.2 r) = none := by
  simp only [locVia] at h
  split at h
  · cases h
  · assumption

/-- The register a CSR root names is kept by a return and a call (not a veneer scratch, not SP, not
the return-address register). -/
structure CsrRegs (arch : Arch) : Prop where
  havoc : ∀ r ∈ arch.csrs, r ∉ arch.havoc
  sp : arch.spReg ∉ arch.csrs
  ra : ∀ r x, arch.raReg = some x → r ∈ arch.csrs → r ≠ x
  lr : ∀ r lr slot, arch.lr = some (lr, slot) → r ∈ arch.csrs → r ≠ lr

theorem CsrRegs.of_archOk (h : ArchOk arch) (havoc : ∀ r ∈ arch.csrs, r ∉ arch.havoc) :
    CsrRegs arch where
  havoc := havoc
  sp := h.sp_csr
  ra := by
    intro r x hx hr e
    subst e
    rcases h.ra with ⟨hn, -, -⟩ | ⟨y, slot, hy, -, hyc, -⟩
    · rw [hn] at hx; cases hx
    · rw [hy] at hx; cases hx; exact hyc hr
  lr := by
    intro r lr slot hl hr e
    subst e
    rcases h.ra with ⟨-, hn, -⟩ | ⟨y, slot', -, hy, hyc, -⟩
    · rw [hn] at hl; cases hl
    · rw [hy] at hl; cases hl; exact hyc hr

theorem mem_savedCsrs {rs : List Nat} {mask r : Nat} (h : r ∈ savedCsrs rs mask) : r ∈ rs := by
  induction rs generalizing mask with
  | nil => simp [savedCsrs] at h
  | cons x xs ih =>
    simp only [savedCsrs, List.mem_append] at h
    rcases h with h | h
    · split at h
      · simp at h; subst h; simp
      · simp at h
    · exact List.mem_cons_of_mem _ (ih h)

/-- The word of a saved CSR's save slot after `FrameEnter`, and the register after `FrameExit`. -/
theorem saveSlot_spec {g : Nat} {bodySp a : BitVec 64} {r : Nat}
    (h : saveSlot arch prog g bodySp r = some a) :
    ∃ k, ∃ hk : k < (prog.saved arch g).length, (prog.saved arch g)[k] = r ∧
      a = bodySp + BitVec.ofNat 64
        (arch.csrSaveSlotOffset (prog.frameSize g) (prog.saved arch g).length k) := by
  unfold saveSlot at h
  cases hi : (prog.saved arch g).idxOf? r with
  | none => rw [hi] at h; cases h
  | some k =>
    rw [hi] at h
    obtain ⟨hk, at_, -⟩ := List.idxOf?_eq_some_iff.mp hi
    exact ⟨k, hk, at_, (Option.some.inj h).symm⟩

theorem saveSlot_none {g : Nat} {bodySp : BitVec 64} {r : Nat}
    (h : saveSlot arch prog g bodySp r = none) : r ∉ prog.saved arch g := by
  unfold saveSlot at h
  intro mem
  cases hi : (prog.saved arch g).idxOf? r with
  | none => exact (List.idxOf?_eq_none_iff.mp hi) mem
  | some k => rw [hi] at h; cases h

/-! ## `FrameExit` + `Ret` -/

/-- **A return moves every root location of the callee's caller frames out by one and keeps its
word**: for the younger frames `L` of a caller frame as seen after the return, the location read
after the return through `L` has the word of the location read before the `FrameExit` through
`L` plus the callee's own entry. `mb` is the machine after the `FrameExit` (the callee's frame
is down, or there was none: `mb = sa.m`). -/
theorem read_exitRet (regs : CsrRegs arch) {sa sc : State W} {mb : MState} {env : MachConsts}
    {pc : Nat}
    (exit : (sa.entered = true ∧
        FrameExitPost arch (prog.saved arch sa.func) (prog.frameSize sa.func) sa.m mb) ∨
      (sa.entered = false ∧ mb = sa.m))
    (ret : RetPost arch mb env pc sc.m) (L : List (Nat × BitVec 64)) (base : BitVec 64)
    (fl : FLoc) (csr : ∀ r, fl = .reg r → r ∈ arch.csrs) :
    sc.read (locVia arch prog L base fl) = sa.read (locVia arch prog (L ++ curFrame arch sa) base fl) := by
  obtain ⟨-, retKeep, retMem, -⟩ := ret
  have memEq : sc.m.mem = sa.m.mem := by
    rw [retMem]
    rcases exit with ⟨-, post⟩ | ⟨-, rfl⟩
    · unfold FrameExitPost at post
      exact post.2.2.2.2.1
    · rfl
  cases hl : locVia arch prog L base fl with
  | slot a =>
    rw [locVia_append_slot hl]
    simp only [State.read, memEq]
  | reg r =>
    have hfl : fl = .reg r := by
      cases fl with
      | slot off => simp [locVia] at hl
      | reg r' =>
        simp only [locVia] at hl
        split at hl
        · cases hl
        · cases hl; rfl
    subst hfl
    have hr := csr r rfl
    have none := locVia_reg_none hl
    have sc_r : sc.m.regs r = mb.regs r :=
      retKeep r (regs.havoc r hr) (fun e => regs.sp (e ▸ hr))
    simp only [State.read, sc_r, locVia, findSome?_append, none, Option.none_or]
    unfold curFrame
    rcases exit with ⟨ent, post⟩ | ⟨ent, rfl⟩
    · unfold FrameExitPost at post
      obtain ⟨-, reload, -, keep, -⟩ := post
      rw [ent, if_pos rfl]
      simp only [List.findSome?_cons, List.findSome?_nil]
      cases hs : saveSlot arch prog sa.func (sa.m.regs arch.spReg) r with
      | some a =>
        obtain ⟨k, hk, at_, rfl⟩ := saveSlot_spec hs
        simp only [State.read]
        rw [← at_]
        exact reload k hk
      | none =>
        simp only [State.read]
        exact keep r (fun e => regs.sp (e ▸ hr)) (saveSlot_none hs)
          (fun lr slot hl' => regs.lr r lr slot hl' hr)
    · rw [ent]; simp [State.read]

/-! ## Call + `FrameEnter` -/

/-- **A call followed by the callee's `FrameEnter` moves every root location of the caller in by
one and keeps its word**: the location read through `L` plus the callee's entry after the
`FrameEnter` (`s2`) has the word of the location read through `L` at the call (`s`). `m1` is the
machine after the call (`CallPost`); `keep` is the caller's words at the call: the slots the
location names (in the caller's and older frames) are untouched by the call and the
`FrameEnter`. -/
theorem read_enter (regs : CsrRegs arch) {s s2 : State W} {m1 : MState} {ra : BitVec 64}
    {env : MachConsts}
    (call : CallPost arch ra s.m env m1)
    (enter : (s2.entered = true ∧
        FrameEnterPost arch (prog.saved arch s2.func) (prog.frameSize s2.func) m1 s2.m) ∨
      (s2.entered = false ∧ s2.m = m1))
    (L : List (Nat × BitVec 64)) (base : BitVec 64) (fl : FLoc)
    (csr : ∀ r, fl = .reg r → r ∈ arch.csrs)
    (keep : ∀ a, locVia arch prog L base fl = .slot a → s2.m.mem.read64 a = s.m.mem.read64 a) :
    s2.read (locVia arch prog (L ++ curFrame arch s2) base fl) = s.read (locVia arch prog L base fl) := by
  cases hl : locVia arch prog L base fl with
  | slot a =>
    rw [locVia_append_slot hl]
    exact keep a hl
  | reg r =>
    have hfl : fl = .reg r := by
      cases fl with
      | slot off => simp [locVia] at hl
      | reg r' =>
        simp only [locVia] at hl
        split at hl
        · cases hl
        · cases hl; rfl
    subst hfl
    have hr := csr r rfl
    have none := locVia_reg_none hl
    obtain ⟨-, -, callKeep, -⟩ := call
    have m1_r : m1.regs r = s.m.regs r :=
      callKeep r (regs.havoc r hr) (fun e => regs.sp (e ▸ hr))
        (fun e => regs.ra r r e hr rfl)
    simp only [locVia, findSome?_append, none, Option.none_or]
    unfold curFrame
    rcases enter with ⟨ent, post⟩ | ⟨ent, e⟩
    · unfold FrameEnterPost at post
      obtain ⟨sp2, regsKeep, saves, -⟩ := post
      rw [ent, if_pos rfl]
      simp only [List.findSome?_cons, List.findSome?_nil]
      cases hs : saveSlot arch prog s2.func (s2.m.regs arch.spReg) r with
      | some a =>
        obtain ⟨k, hk, at_, rfl⟩ := saveSlot_spec hs
        simp only [State.read]
        rw [sp2, saves k hk, at_, m1_r]
      | none =>
        simp only [State.read]
        rw [regsKeep r (fun e => regs.sp (e ▸ hr)), m1_r]
    · rw [ent]; simp [State.read, e, m1_r]

/-! ## The callers' words, as the collector sees them -/

/-- The StackMap rows name CSRs in their `PhysReg` entries (`CertBridge.rootAbs`: a `PhysReg`
root is an index into `csrs`). -/
def RowsCsr (arch : Arch) (prog : Prog) : Prop :=
  ∀ g p rs, prog.stackRoots g p = some rs → ∀ r, FLoc.reg r ∈ rs → r ∈ arch.csrs

/-- The words of the suspended frames' roots of `s`, frame by frame (`machRoots`' second part,
read). -/
def framesWords (arch : Arch) (prog : Prog) (s : State W) : List (BitVec 64) :=
  s.frames.zipIdx.flatMap (fun ⟨fr, j⟩ =>
    ((prog.stackRoots fr.func fr.retOp).getD []).map
      (fun fl => s.read (frameLoc arch prog s j (fr.sp + BitVec.ofNat 64 arch.raPush) fl)))

/-- The words of the roots of the current row `k` of `s` and of its suspended frames
(`machRoots`' first two parts, read). -/
def callerWords (arch : Arch) (prog : Prog) (s : State W) (k : Nat) : List (BitVec 64) :=
  ((prog.stackRoots s.func k).getD []).map (fun fl => s.read (fl.at (s.m.regs arch.spReg))) ++
    framesWords arch prog s

theorem flatMap_zipIdx_shift {α β : Type} (l : List α) (F G : α × Nat → List β)
    (h : ∀ a j, F (a, j + 1) = G (a, j)) :
    ∀ n, (l.zipIdx (n + 1)).flatMap F = (l.zipIdx n).flatMap G := by
  induction l with
  | nil => intro n; rfl
  | cons a l ih =>
    intro n
    simp only [List.zipIdx_cons, List.flatMap_cons]
    rw [h a n, ih (n + 1)]

/-- **After `FrameExit` + `Ret`, the caller sees the words its callee's collector saw**: the
roots of the caller's row at the return op and of its suspended frames read, after the return,
the words the callee's suspended-frame roots read before its `FrameExit`. -/
theorem callerWords_exitRet (regs : CsrRegs arch) (rowsCsr : RowsCsr arch prog)
    {sa sc : State W} {fr : MachFrame} {mb : MState} {env : MachConsts} {pc : Nat}
    (frs : sa.frames = fr :: sc.frames) (func : sc.func = fr.func) (ent : sc.entered = true)
    (sp : sc.m.regs arch.spReg = fr.sp + BitVec.ofNat 64 arch.raPush)
    (exit : (sa.entered = true ∧
        FrameExitPost arch (prog.saved arch sa.func) (prog.frameSize sa.func) sa.m mb) ∨
      (sa.entered = false ∧ mb = sa.m))
    (ret : RetPost arch mb env pc sc.m) :
    callerWords arch prog sc fr.retOp = framesWords arch prog sa := by
  have one : ∀ (L : List (Nat × BitVec 64)) base fl, (∀ r, fl = .reg r → r ∈ arch.csrs) →
      sc.read (locVia arch prog L base fl) =
        sa.read (locVia arch prog (L ++ curFrame arch sa) base fl) :=
    fun L base fl c => read_exitRet regs exit ret L base fl c
  unfold callerWords framesWords
  rw [frs, List.zipIdx_cons, List.flatMap_cons]
  congr 1
  · rw [func]
    apply List.map_congr_left
    intro fl hfl
    have c : ∀ r, fl = .reg r → r ∈ arch.csrs := by
      intro r e; subst e
      cases hrs : prog.stackRoots fr.func fr.retOp with
      | none => rw [hrs] at hfl; simp at hfl
      | some rs => rw [hrs] at hfl; exact rowsCsr _ _ rs hrs r hfl
    have y0 : youngerFrames arch sa 0 = [] ++ curFrame arch sa := by
      unfold youngerFrames curFrame; simp
    rw [at_eq (arch := arch) (prog := prog), frameLoc_eq, y0, sp, one [] _ fl c]
  · refine (flatMap_zipIdx_shift sc.frames _ _ ?_ 0).symm
    intro fr' j
    simp only
    apply List.map_congr_left
    intro fl hfl
    have c : ∀ r, fl = .reg r → r ∈ arch.csrs := by
      intro r e; subst e
      cases hrs : prog.stackRoots fr'.func fr'.retOp with
      | none => rw [hrs] at hfl; simp at hfl
      | some rs => rw [hrs] at hfl; exact rowsCsr _ _ rs hrs r hfl
    rw [frameLoc_eq, frameLoc_eq, youngerFrames_push frs ent func sp j, one _ _ fl c]

/-- The locations of the roots of the current row `k` of `s` and of its suspended frames
(`machRoots`' first two parts). -/
def callerLocs (arch : Arch) (prog : Prog) (s : State W) (k : Nat) : List Loc :=
  ((prog.stackRoots s.func k).getD []).map (FLoc.at (s.m.regs arch.spReg)) ++
    s.frames.zipIdx.flatMap (fun ⟨fr, j⟩ =>
      ((prog.stackRoots fr.func fr.retOp).getD []).map
        (frameLoc arch prog s j (fr.sp + BitVec.ofNat 64 arch.raPush)))

theorem callerLocs_sub_machRoots {arch : Arch} {abi : Abi} {prog : Prog} {s : State W}
    {k liveX : Nat} {l : Loc} (h : l ∈ callerLocs arch prog s k) :
    l ∈ machRoots arch abi prog s k liveX := by
  unfold callerLocs at h
  unfold machRoots
  simp only [List.mem_append] at h ⊢
  exact .inl (.inl h)

theorem flatMap_zipIdx_shift' {α β : Type} (F G : α × Nat → List β) :
    ∀ (l : List α) n, (∀ a j, (a, j) ∈ l.zipIdx n → F (a, j + 1) = G (a, j)) →
      (l.zipIdx (n + 1)).flatMap F = (l.zipIdx n).flatMap G := by
  intro l
  induction l with
  | nil => intro n _; rfl
  | cons a l ih =>
    intro n h
    simp only [List.zipIdx_cons, List.flatMap_cons]
    rw [h a n (by simp), ih (n + 1) (fun b j m => h b j (by simp [m]))]

/-- **After a call and the callee's `FrameEnter`, the callee's collector sees the caller's
words**: the roots of the callee's suspended frames (the caller at the call's return op `k`, then
the caller's own suspended frames) read, after the `FrameEnter`, the words the caller's roots read
at the call. `keep`: the call and the `FrameEnter` leave the caller's root slots alone. -/
theorem framesWords_enter (regs : CsrRegs arch) (rowsCsr : RowsCsr arch prog)
    {s s2 : State W} {m1 : MState} {ra : BitVec 64} {env : MachConsts} {k : Nat}
    (call : CallPost arch ra s.m env m1)
    (frs : s2.frames = ⟨s.func, k, m1.regs arch.spReg⟩ :: s.frames) (ent : s.entered = true)
    (enter : (s2.entered = true ∧
        FrameEnterPost arch (prog.saved arch s2.func) (prog.frameSize s2.func) m1 s2.m) ∨
      (s2.entered = false ∧ s2.m = m1))
    (keep : ∀ a, Loc.slot a ∈ callerLocs arch prog s k → s2.m.mem.read64 a = s.m.mem.read64 a) :
    framesWords arch prog s2 = callerWords arch prog s k := by
  have sp1 : s.m.regs arch.spReg = m1.regs arch.spReg + BitVec.ofNat 64 arch.raPush := by
    rw [call.1]; simp
  have rowCsr : ∀ g p fl, fl ∈ (prog.stackRoots g p).getD [] → ∀ r, fl = .reg r → r ∈ arch.csrs := by
    intro g p fl hfl r e; subst e
    cases hrs : prog.stackRoots g p with
    | none => rw [hrs] at hfl; simp at hfl
    | some rs => rw [hrs] at hfl; exact rowsCsr _ _ rs hrs r hfl
  unfold callerWords framesWords
  rw [frs, List.zipIdx_cons, List.flatMap_cons]
  congr 1
  · apply List.map_congr_left
    intro fl hfl
    have y0 : youngerFrames arch s2 0 = [] ++ curFrame arch s2 := by
      unfold youngerFrames curFrame; simp
    rw [at_eq (arch := arch) (prog := prog), frameLoc_eq, y0, ← sp1]
    refine read_enter regs call enter [] _ fl (rowCsr _ _ fl hfl) (fun a ha => keep a ?_)
    unfold callerLocs
    refine List.mem_append_left _ (List.mem_map.mpr ⟨fl, hfl, ?_⟩)
    rw [at_eq (arch := arch) (prog := prog)]; exact ha
  · refine flatMap_zipIdx_shift' _ _ s.frames 0 ?_
    intro fr' j mem
    simp only
    apply List.map_congr_left
    intro fl hfl
    rw [frameLoc_eq, frameLoc_eq, youngerFrames_push frs ent rfl sp1 j]
    refine read_enter regs call enter _ _ fl (rowCsr _ _ fl hfl) (fun a ha => keep a ?_)
    unfold callerLocs
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(fr', j), mem, ?_⟩)
    exact List.mem_map.mpr ⟨fl, hfl, by rw [frameLoc_eq]; exact ha⟩

/-! ## The caller's words survive the call and the `FrameEnter` -/

/-- **`keep` of `read_enter` / `framesWords_enter`, from the stack layout**: a word at or above the
call's SP (and not wrapping) is untouched by the call (it pushes the return address just below SP,
or writes no memory) and by the callee's `FrameEnter` (it writes only its frame, below that), given
that the callee's frame and the return address fit below SP (`room`: the `frameEnter` and `callFunc`
steps' stack-bound premises). The caller's root slots are such words: `RootsInStack` /
`CurRootsInStack` (K2). -/
theorem keep_of_callEnter (archOk : ArchOk arch) {s s2 : State W} {m1 : MState} {ra : BitVec 64}
    {env : MachConsts}
    (call : CallPost arch ra s.m env m1)
    (enter : (s2.entered = true ∧
        FrameEnterPost arch (prog.saved arch s2.func) (prog.frameSize s2.func) m1 s2.m) ∨
      (s2.entered = false ∧ s2.m = m1))
    (room : prog.frameSize s2.func + arch.raPush ≤ (s.m.regs arch.spReg).toNat)
    {a : BitVec 64} (lo : (s.m.regs arch.spReg).toNat ≤ a.toNat) (hi : a.toNat + 8 ≤ 2 ^ 64) :
    s2.m.mem.read64 a = s.m.mem.read64 a := by
  obtain ⟨sp1, ramem, -⟩ := call
  have raLe := archOk.raPush_le
  -- the call
  have m1mem : m1.mem.read64 a = s.m.mem.read64 a := by
    rcases archOk.ra with ⟨hn, -, h8⟩ | ⟨r, slot, hr, -⟩
    · rw [hn] at ramem
      simp only at ramem
      rw [ramem]
      apply read64_write64_apart
      have le : BitVec.ofNat 64 arch.raPush ≤ s.m.regs arch.spReg := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have e1 : (s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush).toNat =
          (s.m.regs arch.spReg).toNat - arch.raPush := by
        rw [BitVec.toNat_sub_of_le le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have le2 : s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush ≤ a := by
        rw [BitVec.le_def, e1]; omega
      unfold Apart8
      rw [BitVec.toNat_sub_of_le le2, e1]
      omega
    · rw [hr] at ramem
      rw [ramem.2]
  rcases enter with ⟨-, post⟩ | ⟨-, e⟩
  · unfold FrameEnterPost at post
    obtain ⟨-, -, -, -, outside, -⟩ := post
    rw [← m1mem]
    apply read64_congr
    intro i hi
    apply outside
    have spv : (m1.regs arch.spReg).toNat = (s.m.regs arch.spReg).toNat - arch.raPush := by
      rw [sp1]
      have le : BitVec.ofNat 64 arch.raPush ≤ s.m.regs arch.spReg := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      rw [BitVec.toNat_sub_of_le le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have le3 : BitVec.ofNat 64 (prog.frameSize s2.func) ≤ m1.regs arch.spReg := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have e2 : (m1.regs arch.spReg - BitVec.ofNat 64 (prog.frameSize s2.func)).toNat =
        (m1.regs arch.spReg).toNat - prog.frameSize s2.func := by
      rw [BitVec.toNat_sub_of_le le3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have ai : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
      rw [BitVec.toNat_add_of_lt] <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] <;> omega
    have le4 : m1.regs arch.spReg - BitVec.ofNat 64 (prog.frameSize s2.func) ≤ a + BitVec.ofNat 64 i := by
      rw [BitVec.le_def, e2, ai]; omega
    rw [BitVec.toNat_sub_of_le le4, e2, ai]
    omega
  · rw [e]; exact m1mem

end BeamcProofs.Sim.MachEvFrameLoc

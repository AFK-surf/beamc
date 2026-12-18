import BeamcProofs.RouteB.Checker.Callee
import BeamcProofs.Sim.OffKeep
import BeamcProofs.RouteB.Checker.CalleeCallPost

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

/-! ## Edges that move no caller-visible word

An edge whose two views agree on the registers, memory, process, frames and stack bounds, and on
where every caller frame's root lives (`frameLoc`), keeps everything (`edgeKeeps_of_same`). -/

/-- **`EdgeKeeps` of an edge that moves nothing the caller can see.** -/
theorem edgeKeeps_of_same {s u u' : State W}
    (hregs : u'.m.regs = u.m.regs) (hmem : u'.m.mem = u.m.mem) (hproc : u'.proc = u.proc)
    (hfr : u'.frames = u.frames) (hlo : u'.stackLo = u.stackLo)
    (hfl : ∀ j base x, frameLoc arch prog u' j base x = frameLoc arch prog u j base x) :
    EdgeKeeps arch abi prog s u u' := by
  have hhv : heapView arch prog u' = heapView arch prog u := by
    unfold heapView; rw [hregs, hmem, hproc]
  have hrd : ∀ l, u'.read l = u.read l := by
    intro l; cases l <;> simp [State.read, hregs, hmem]
  have hcw : ∀ f, ctxWord abi u' f = ctxWord abi u f := by
    intro f; unfold ctxWord; rw [hmem, hproc]
  refine ⟨by rw [hregs], by rw [hproc], fun a _ _ => .inl (by rw [hmem]), ?_, ?_, ?_, ?_⟩
  · intro i x v _ _ hr
    have hl : lvlLoc arch prog u' 1 i x = lvlLoc arch prog u 1 i x := by
      unfold lvlLoc; simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, hfr]
      exact hfl _ _ _
    rw [hhv, hl, hrd]; exact hr
  · rw [hhv, hproc]
    exact ⟨⟨le_refl _, fun _ w _ hw r => ⟨w, hw, r⟩⟩, ⟨le_refl _, fun _ w _ hw r => ⟨w, hw, r⟩⟩,
      ⟨le_refl _, fun _ w _ hw r => ⟨w, hw, r⟩⟩, ⟨le_refl _, fun _ w _ hw r => ⟨w, hw, r⟩⟩⟩
  · intro r _ _
    unfold homeCsr; rw [hfl, hrd]
  · intro h
    refine ⟨hlo, ?_, ?_⟩ <;> rw [hcw] <;> first | exact h | exact le_refl _

/-- `frameLoc` is the same once the current activation's frame is up, when the current function
saves no CSR (its save area is empty): the frame it adds to `youngerFrames` has no save slot. -/
theorem frameLoc_enter_nosave {u : State W} (e : Bool) (pc : Nat)
    (hsav : prog.saved arch u.func = []) (j : Nat) (base : BitVec 64) (x : FLoc) :
    frameLoc arch prog { u with m := { u.m with pc := pc }, entered := e } j base x =
      frameLoc arch prog u j base x := by
  cases x with
  | slot off => rfl
  | reg r =>
    have hyf : ∀ v : State W, v.frames = u.frames → v.func = u.func →
        v.m.regs = u.m.regs →
        (youngerFrames arch v j).findSome? (fun gb => saveSlot arch prog gb.1 gb.2 r) =
          ((u.frames.take j).reverse.map fun fr => (fr.func, fr.sp + BitVec.ofNat 64 arch.raPush)).findSome?
            (fun gb => saveSlot arch prog gb.1 gb.2 r) := by
      intro v hf hfn _
      unfold youngerFrames
      rw [List.findSome?_append, hf]
      rcases Bool.eq_false_or_eq_true v.entered with h | h <;> simp [h, saveSlot, hfn, hsav]
    show (match (youngerFrames arch _ j).findSome? (fun gb => saveSlot arch prog gb.1 gb.2 r) with
      | some a => Loc.slot a | none => Loc.reg r) =
      (match (youngerFrames arch u j).findSome? (fun gb => saveSlot arch prog gb.1 gb.2 r) with
      | some a => Loc.slot a | none => Loc.reg r)
    rw [hyf { u with m := { u.m with pc := pc }, entered := e } rfl rfl rfl, hyf u rfl rfl rfl]

/-- **`EdgeKeeps` of `FrameEnter 0` / `FrameExit 0`** (`frameNop`: the pc advances and the frame is
up), whatever the two views' phases, when the function saves no CSR (`hsav`; a zero-size frame has no
save area, V1b `CSR-SLOTS`). -/
theorem edgeKeeps_frameNop {s t : State W} (b b' : Bool)
    (hsav : prog.saved arch t.func = []) :
    EdgeKeeps arch abi prog s (frameView b t)
      (frameView b' { t with m := t.m.adv, entered := true }) := by
  have hsv : ∀ c : Bool, prog.saved arch (frameView c t).func = [] := by
    intro c; cases c <;> simpa [frameView] using hsav
  have he : frameView b' { t with m := t.m.adv, entered := true } =
      { frameView b t with m := { (frameView b t).m with pc := t.m.pc + 1 }, entered := b' } := by
    cases b <;> cases b' <;> rfl
  rw [he]
  exact edgeKeeps_of_same rfl rfl rfl rfl rfl
    (frameLoc_enter_nosave b' _ (hsv b))

/-! ## Edges that only grow the heap view and write outside the caller's words

A step that keeps `ctx`, SP, the frame phase, the frames and the process, whose heap view only grows
(`HeapView.Le`: allocation above the heap register), and that leaves every word the caller can see
(its live stack, its roots' locations, its CSR homes, the stack-limit word) unchanged keeps
`SoFar` (`edgeKeeps_of_le`). `localOp` is its first user (`edgeKeeps_localOp`). -/

/-- `frameLoc` depends only on the frames, the frame phase, the function and SP. -/
theorem frameLoc_congr {u u' : State W} (hfr : u'.frames = u.frames) (hen : u'.entered = u.entered)
    (hfn : u'.func = u.func) (hsp : u'.m.regs arch.spReg = u.m.regs arch.spReg)
    (j : Nat) (base : BitVec 64) (x : FLoc) :
    frameLoc arch prog u' j base x = frameLoc arch prog u j base x := by
  cases x with
  | slot off => rfl
  | reg r =>
    have hy : youngerFrames arch u' j = youngerFrames arch u j := by
      unfold youngerFrames; rw [hfr, hen, hfn, hsp]
    show (match (youngerFrames arch u' j).findSome? (fun gb => saveSlot arch prog gb.1 gb.2 r) with
      | some a => Loc.slot a | none => Loc.reg r) =
      (match (youngerFrames arch u j).findSome? (fun gb => saveSlot arch prog gb.1 gb.2 r) with
      | some a => Loc.slot a | none => Loc.reg r)
    rw [hy]

/-- **`EdgeKeeps` of a step that only grows the heap view** and writes none of the caller's words. -/
theorem edgeKeeps_of_le {s u u' : State W}
    (hctx : u'.m.regs arch.ctxReg = u.m.regs arch.ctxReg)
    (hproc : u'.proc = u.proc) (hfr : u'.frames = u.frames) (hlo : u'.stackLo = u.stackLo)
    (hfl : ∀ j base x, frameLoc arch prog u' j base x = frameLoc arch prog u j base x)
    (hle : HeapView.Le (heapView arch prog u) (heapView arch prog u'))
    (hstack : ∀ a, InStack arch s a → a % 8 = 0 →
      u'.m.mem.read64 (BitVec.ofNat 64 a) = u.m.mem.read64 (BitVec.ofNat 64 a))
    (hroot : ∀ i x, i ≤ s.frames.length → x ∈ rowAt prog s i →
      u'.read (lvlLoc arch prog u 1 i x) = u.read (lvlLoc arch prog u 1 i x))
    (hcsr : ∀ r ∈ arch.csrs, Loc.reg r ∉ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true) →
      u'.read (frameLoc arch prog u 0 0 (.reg r)) = u.read (frameLoc arch prog u 0 0 (.reg r)))
    (hlim : ctxWord abi u' .stackLimit = ctxWord abi u .stackLimit) :
    EdgeKeeps arch abi prog s u u' := by
  have hll : ∀ i x, lvlLoc arch prog u' 1 i x = lvlLoc arch prog u 1 i x := by
    intro i x
    unfold lvlLoc; simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, hfr]
    exact hfl _ _ _
  have wk : ∀ ws, WordsKeep (heapView arch prog u) (heapView arch prog u') ws ws :=
    fun _ => ⟨le_refl _, fun _ w _ hw r => ⟨w, hw, FullRepr.mono hle r⟩⟩
  refine ⟨hctx, by rw [hproc], fun a ha h8 => .inl (hstack a ha h8), ?_, ?_, ?_, ?_⟩
  · intro i x v hi hx hr
    rw [hll, hroot i x hi hx]; exact FullRepr.mono hle hr
  · rw [hproc]; exact ⟨wk _, wk _, wk _, wk _⟩
  · intro r hr hnr
    unfold homeCsr; rw [hfl]; exact hcsr r hr hnr
  · intro h
    refine ⟨hlo, ?_, ?_⟩ <;> rw [hlim] <;> first | exact h | exact le_refl _

/-- **`EdgeKeeps` of a local op** (`localOp`: `t.m` steps to `m'`, nothing else moves; the frame
phase is the same on both sides). Premises, by owner: `ctx` and SP kept (pinned registers, never
allocated; C2), the heap view only grows (allocation above the heap register,
`FullReprAlloc.heapView_le_bump`; C2), and no word the caller sees is written (own-frame stores only,
V1b `writes_outside_frame` / `CSR-SLOTS`). -/
theorem edgeKeeps_localOp {s t : State W} {m' : MState} (b : Bool)
    (hctx : m'.regs arch.ctxReg = t.m.regs arch.ctxReg)
    (hsp : m'.regs arch.spReg = t.m.regs arch.spReg)
    (hle : HeapView.Le (heapView arch prog (frameView b t))
      (heapView arch prog (frameView b { t with m := m' })))
    (hstack : ∀ a, InStack arch s a → a % 8 = 0 →
      m'.mem.read64 (BitVec.ofNat 64 a) = t.m.mem.read64 (BitVec.ofNat 64 a))
    (hroot : ∀ i x, i ≤ s.frames.length → x ∈ rowAt prog s i →
      (frameView b { t with m := m' }).read (lvlLoc arch prog (frameView b t) 1 i x) =
        (frameView b t).read (lvlLoc arch prog (frameView b t) 1 i x))
    (hcsr : ∀ r ∈ arch.csrs, Loc.reg r ∉ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true) →
      (frameView b { t with m := m' }).read (frameLoc arch prog (frameView b t) 0 0 (.reg r)) =
        (frameView b t).read (frameLoc arch prog (frameView b t) 0 0 (.reg r)))
    (hlim : m'.mem.read64 (t.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .stackLimit)) =
      t.m.mem.read64 (t.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .stackLimit))) :
    EdgeKeeps arch abi prog s (frameView b t) (frameView b { t with m := m' }) := by
  cases b <;>
  exact edgeKeeps_of_le hctx rfl rfl rfl (frameLoc_congr rfl rfl rfl hsp) hle hstack hroot hcsr hlim

/-! ## `FrameEnter`: the frame goes up, the callee's CSR save slots take the caller's CSRs

`FrameEnter frame` (nonzero) lowers SP by `frame`, stores each CSR the function saves in its slot and
writes nothing outside `[sp - frame, sp)` (`FrameEnterPost`). Seen from the caller, a CSR root that no
older frame saved moves from its register to the callee's save slot with the same word (`frameLoc`
gains the callee's frame), every other location keeps its word. The premises are that the new frame
misses every word the caller sees (`OutOfFrame`: its live stack, its roots' slots, the stack-limit
word; from `Separated` and the frame chain), that the heap view only grows over the step, and that SP
is no root and no CSR. -/

/-- The eight bytes at `a` miss the frame `FrameEnter frame` opens below `sp`. -/
def OutOfFrame (sp : BitVec 64) (frame : Nat) (a : BitVec 64) : Prop :=
  ∀ i < 8, ¬ ((a + BitVec.ofNat 64 i) - (sp - BitVec.ofNat 64 frame)).toNat < frame

/-- The frame's two views around `FrameEnter`: a caller root's location is the same, or it is a CSR
`r` that moved from its register to the callee's save slot, which holds the register's word. -/
theorem frameLoc_frameEnter {t : State W} {frame : Nat} {m' : MState}
    (hsave : ∀ k (h : k < (prog.saved arch t.func).length), m'.mem.read64
      ((t.m.regs arch.spReg - BitVec.ofNat 64 frame) +
        BitVec.ofNat 64 (arch.csrSaveSlotOffset frame (prog.saved arch t.func).length k)) =
      t.m.regs (prog.saved arch t.func)[k])
    (hsp' : m'.regs arch.spReg = t.m.regs arch.spReg - BitVec.ofNat 64 frame)
    (hfs : frame = prog.frameSize t.func)
    (j : Nat) (base : BitVec 64) (x : FLoc) :
    frameLoc arch prog { t with m := m', entered := true } j base x =
        frameLoc arch prog { t with entered := false } j base x ∨
      ∃ r a, x = .reg r ∧ frameLoc arch prog { t with entered := false } j base x = .reg r ∧
        frameLoc arch prog { t with m := m', entered := true } j base x = .slot a ∧
        m'.mem.read64 a = t.m.regs r ∧
        ∃ k, k < (prog.saved arch t.func).length ∧
          a = (t.m.regs arch.spReg - BitVec.ofNat 64 frame) +
            BitVec.ofNat 64 (arch.csrSaveSlotOffset frame (prog.saved arch t.func).length k) := by
  cases x with
  | slot off => exact .inl rfl
  | reg r =>
    let g := fun gb : Nat × BitVec 64 => saveSlot arch prog gb.1 gb.2 r
    have hy : youngerFrames arch { t with m := m', entered := true } j =
        youngerFrames arch { t with entered := false } j ++
          [(t.func, t.m.regs arch.spReg - BitVec.ofNat 64 frame)] := by
      simp [youngerFrames, hsp']
    show (match (youngerFrames arch { t with m := m', entered := true } j).findSome? g with
        | some a => Loc.slot a | none => Loc.reg r) =
        (match (youngerFrames arch { t with entered := false } j).findSome? g with
        | some a => Loc.slot a | none => Loc.reg r) ∨
      ∃ r' a, FLoc.reg r = .reg r' ∧
        (match (youngerFrames arch { t with entered := false } j).findSome? g with
          | some a => Loc.slot a | none => Loc.reg r) = .reg r' ∧
        (match (youngerFrames arch { t with m := m', entered := true } j).findSome? g with
          | some a => Loc.slot a | none => Loc.reg r) = .slot a ∧
        m'.mem.read64 a = t.m.regs r' ∧
        ∃ k, k < (prog.saved arch t.func).length ∧
          a = (t.m.regs arch.spReg - BitVec.ofNat 64 frame) +
            BitVec.ofNat 64 (arch.csrSaveSlotOffset frame (prog.saved arch t.func).length k)
    rw [hy, List.findSome?_append]
    cases hY : (youngerFrames arch { t with entered := false } j).findSome? g with
    | some a => exact .inl rfl
    | none =>
      simp only [Option.none_or, List.findSome?_cons, List.findSome?_nil]
      cases hg : g (t.func, t.m.regs arch.spReg - BitVec.ofNat 64 frame) with
      | none => exact .inl rfl
      | some a =>
        refine .inr ⟨r, a, rfl, rfl, rfl, ?_⟩
        simp only [g, saveSlot, Option.map_eq_some_iff] at hg
        obtain ⟨k, hk, rfl⟩ := hg
        obtain ⟨hkl, hkr, -⟩ := List.idxOf?_eq_some_iff.mp hk
        refine ⟨?_, k, hkl, by rw [hfs]⟩
        rw [← hfs, hsave k hkl, hkr]

/-- **`EdgeKeeps` of `FrameEnter frame`** (nonzero; the frame phase flips: down before, up after). -/
theorem edgeKeeps_frameEnter {s t : State W} {frame : Nat} {m' : MState}
    (post : FrameEnterPost arch (prog.saved arch t.func) frame t.m m')
    (hfs : frame = prog.frameSize t.func)
    (hctxsp : arch.ctxReg ≠ arch.spReg) (hcsp : arch.spReg ∉ arch.csrs)
    (hle : HeapView.Le (heapView arch prog (frameView false t))
      (heapView arch prog (frameView true { t with m := m', entered := true })))
    (hstk : ∀ a, InStack arch s a → a % 8 = 0 →
      OutOfFrame (t.m.regs arch.spReg) frame (BitVec.ofNat 64 a))
    (hrt : ∀ i x a, i ≤ s.frames.length → x ∈ rowAt prog s i →
      lvlLoc arch prog (frameView false t) 1 i x = .slot a →
      OutOfFrame (t.m.regs arch.spReg) frame a)
    (hreg : ∀ i r, i ≤ s.frames.length → FLoc.reg r ∈ rowAt prog s i → r ≠ arch.spReg)
    (hlim : OutOfFrame (t.m.regs arch.spReg) frame
      (t.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .stackLimit))) :
    EdgeKeeps arch abi prog s (frameView false t) (frameView true { t with m := m', entered := true }) := by
  obtain ⟨hsp', hregs, hsave, -, hmem, -⟩ := post
  have rd : ∀ a, OutOfFrame (t.m.regs arch.spReg) frame a → m'.mem.read64 a = t.m.mem.read64 a :=
    fun a h => read64_congr (fun i hi => hmem _ (h i hi))
  have hfl := frameLoc_frameEnter (prog := prog) hsave hsp' hfs
  change EdgeKeeps arch abi prog s { t with entered := false } { t with m := m', entered := true }
  change HeapView.Le (heapView arch prog { t with entered := false })
    (heapView arch prog { t with m := m', entered := true }) at hle
  have hlv : ∀ (u : State W) i x, lvlLoc arch prog u 1 i x =
      frameLoc arch prog u i (((u.frames[i]?).map fun fr => fr.sp + BitVec.ofNat 64 arch.raPush).getD 0) x := by
    intro u i x; unfold lvlLoc; simp
  have wk : ∀ ws, WordsKeep (heapView arch prog { t with entered := false })
      (heapView arch prog { t with m := m', entered := true }) ws ws :=
    fun _ => ⟨le_refl _, fun _ w _ hw r => ⟨w, hw, FullRepr.mono hle r⟩⟩
  refine ⟨hregs _ hctxsp, rfl, fun a ha h8 => .inl (rd _ (hstk a ha h8)), ?_, ?_, ?_, ?_⟩
  · intro i x v hi hx hr
    refine FullRepr.mono hle ?_
    rw [hlv] at hr ⊢
    rcases hfl i (((t.frames[i]?).map fun fr => fr.sp + BitVec.ofNat 64 arch.raPush).getD 0) x with
      he | ⟨r, a, rfl, h0, h1, h2, -⟩
    · rw [he]
      revert hr
      cases hl : frameLoc arch prog { t with entered := false } i
          (((t.frames[i]?).map fun fr => fr.sp + BitVec.ofNat 64 arch.raPush).getD 0) x with
      | slot a =>
        intro hr
        have := rd a (hrt i x a hi hx (by rw [hlv]; exact hl))
        simpa [State.read, this] using hr
      | reg r =>
        intro hr
        have hx' : x = .reg r := by
          cases x with
          | slot off => simp [frameLoc] at hl
          | reg r' =>
            simp only [frameLoc] at hl
            split at hl <;> simp_all
        subst hx'
        have := hregs r (hreg i r hi hx)
        simpa [State.read, this] using hr
    · rw [h1]; rw [h0] at hr
      simpa [State.read, h2] using hr
  · exact ⟨wk _, wk _, wk _, wk _⟩
  · intro r hr _
    have hrs : r ≠ arch.spReg := fun h => hcsp (h ▸ hr)
    unfold homeCsr
    rcases hfl 0 0 (.reg r) with he | ⟨r', a, hrr, h0, h1, h2, -⟩
    · rw [he]
      have h0 : frameLoc arch prog { t with entered := false } 0 0 (.reg r) = .reg r := by
        simp [frameLoc, youngerFrames]
      rw [h0]; exact hregs r hrs
    · cases hrr; rw [h1, h0]; exact h2
  · intro h
    have hcw : ctxWord abi { t with m := m', entered := true } .stackLimit =
        ctxWord abi { t with entered := false } .stackLimit := rd _ hlim
    refine ⟨rfl, ?_, ?_⟩ <;> rw [hcw] <;> first | exact h | exact le_refl _

/-! ## `FrameExit`: the callee's CSR save slots go back into the registers

`FrameExit frame` (nonzero) reloads each saved CSR from its slot, raises SP and writes no memory
(`FrameExitPost`). Seen from the caller, a CSR root held in the callee's save slot returns to its
register with the same word; every other location keeps its word. -/

/-- **A caller root's word across `FrameExit`**: read at its location after the step (frame down)
it is the word read at its location before (frame up). -/
theorem read_frameExit {t : State W} {frame : Nat} {m' : MState}
    (post : FrameExitPost arch (prog.saved arch t.func) frame t.m m')
    (hen : t.entered = true) (hfs : frame = prog.frameSize t.func)
    (j : Nat) (base : BitVec 64) (x : FLoc)
    (hok : ∀ r, x = .reg r → r ≠ arch.spReg ∧ ∀ lr slot, arch.lr = some (lr, slot) → r ≠ lr) :
    State.read { t with m := m', entered := false }
        (frameLoc arch prog { t with m := m', entered := false } j base x) =
      t.read (frameLoc arch prog t j base x) := by
  obtain ⟨hsp', hload, -, hkeep, hmem, -⟩ := post
  cases x with
  | slot off => simp [frameLoc, State.read, hmem]
  | reg r =>
    obtain ⟨hrs, hrl⟩ := hok r rfl
    let g := fun gb : Nat × BitVec 64 => saveSlot arch prog gb.1 gb.2 r
    have hy : youngerFrames arch t j =
        youngerFrames arch { t with m := m', entered := false } j ++
          [(t.func, t.m.regs arch.spReg)] := by
      simp [youngerFrames, hen]
    show State.read { t with m := m', entered := false }
        (match (youngerFrames arch { t with m := m', entered := false } j).findSome? g with
          | some a => Loc.slot a | none => Loc.reg r) =
      t.read (match (youngerFrames arch t j).findSome? g with
          | some a => Loc.slot a | none => Loc.reg r)
    rw [hy, List.findSome?_append]
    cases hY : (youngerFrames arch { t with m := m', entered := false } j).findSome? g with
    | some a => simp [State.read, hmem]
    | none =>
      simp only [Option.none_or, List.findSome?_cons, List.findSome?_nil]
      cases hg : g (t.func, t.m.regs arch.spReg) with
      | none =>
        simp only [g, saveSlot, Option.map_eq_none_iff, List.idxOf?_eq_none_iff] at hg
        exact hkeep r hrs hg hrl
      | some a =>
        simp only [g, saveSlot, Option.map_eq_some_iff] at hg
        obtain ⟨k, hk, rfl⟩ := hg
        obtain ⟨hkl, hkr, -⟩ := List.idxOf?_eq_some_iff.mp hk
        show m'.regs r = t.m.mem.read64 _
        rw [← hkr, hload k hkl, hfs]

/-- **`EdgeKeeps` of `FrameExit frame`** (nonzero; the frame phase flips: up before, down after). -/
theorem edgeKeeps_frameExit {s t : State W} {frame : Nat} {m' : MState}
    (post : FrameExitPost arch (prog.saved arch t.func) frame t.m m')
    (hen : t.entered = true) (hfs : frame = prog.frameSize t.func)
    (hctx : m'.regs arch.ctxReg = t.m.regs arch.ctxReg)
    (hcsp : arch.spReg ∉ arch.csrs)
    (hcl : ∀ r ∈ arch.csrs, ∀ lr slot, arch.lr = some (lr, slot) → r ≠ lr)
    (hle : HeapView.Le (heapView arch prog (frameView true t))
      (heapView arch prog (frameView false { t with m := m' })))
    (hreg : ∀ i r, i ≤ s.frames.length → FLoc.reg r ∈ rowAt prog s i →
      r ≠ arch.spReg ∧ ∀ lr slot, arch.lr = some (lr, slot) → r ≠ lr) :
    EdgeKeeps arch abi prog s (frameView true t) (frameView false { t with m := m' }) := by
  have hmem : m'.mem = t.m.mem := post.2.2.2.2.1
  have rd := read_frameExit (prog := prog) post hen hfs
  change EdgeKeeps arch abi prog s t { t with m := m', entered := false }
  change HeapView.Le (heapView arch prog t)
    (heapView arch prog { t with m := m', entered := false }) at hle
  have wk : ∀ ws, WordsKeep (heapView arch prog t)
      (heapView arch prog { t with m := m', entered := false }) ws ws :=
    fun _ => ⟨le_refl _, fun _ w _ hw r => ⟨w, hw, FullRepr.mono hle r⟩⟩
  refine ⟨hctx, rfl, fun a _ _ => .inl (by rw [hmem]), ?_, ?_, ?_, ?_⟩
  · intro i x v hi hx hr
    refine FullRepr.mono hle ?_
    have hl : ∀ (u : State W), lvlLoc arch prog u 1 i x =
        frameLoc arch prog u i (((u.frames[i]?).map fun fr => fr.sp + BitVec.ofNat 64 arch.raPush).getD 0) x := by
      intro u; unfold lvlLoc; simp
    rw [hl] at hr ⊢
    rw [rd i _ x (fun r hrx => hreg i r hi (hrx ▸ hx))]
    exact hr
  · exact ⟨wk _, wk _, wk _, wk _⟩
  · intro r hr _
    unfold homeCsr
    exact rd 0 0 (.reg r) (fun r' h => by
      cases h; exact ⟨fun e => hcsp (e ▸ hr), hcl r hr⟩)
  · intro h
    have hcw : ctxWord abi { t with m := m', entered := false } .stackLimit =
        ctxWord abi t .stackLimit := by unfold ctxWord; rw [show ({ t with m := m', entered := false } : State W).m.mem = t.m.mem from hmem]
    refine ⟨rfl, ?_, ?_⟩ <;> rw [hcw] <;> first | exact h | exact le_refl _

/-! ## Tail jumps to a function: the callee's activation goes on as another function

`TailJmpFunc` (`tailFunc`) keeps the memory and every register off the architecture's scratch set
(`TailPost`), and runs from a frame that is down (`entered := false`, after its `FrameExit`; the walk's
`Up` is false on both sides). Seen from the caller nothing moves. -/

/-- **`EdgeKeeps` of `tailFunc`** (frame down on both sides). Premises: `ctx`, the heap register and
the caller's register roots and CSRs are off the scratch set `arch.havoc` (arch facts). -/
theorem edgeKeeps_tailFunc {s t : State W} {f : Nat} {m' : MState} {env : MachConsts}
    (post : TailPost arch t.m env m')
    (hctx : arch.ctxReg ∉ arch.havoc) (hheap : arch.heapReg ∉ arch.havoc)
    (hreg : ∀ i r, i ≤ s.frames.length → FLoc.reg r ∈ rowAt prog s i → r ∉ arch.havoc)
    (hcsr : ∀ r ∈ arch.csrs, r ∉ arch.havoc) :
    EdgeKeeps arch abi prog s (frameView false t)
      (frameView false { t with m := m', func := f, entered := false }) := by
  obtain ⟨hregs, hmem, -⟩ := post
  change EdgeKeeps arch abi prog s { t with entered := false }
    { t with m := m', func := f, entered := false }
  have hfl : ∀ j base x, frameLoc arch prog { t with m := m', func := f, entered := false } j base x =
      frameLoc arch prog { t with entered := false } j base x := by
    intro j base x
    cases x with
    | slot off => rfl
    | reg r =>
      have hy : youngerFrames arch { t with m := m', func := f, entered := false } j =
          youngerFrames arch { t with entered := false } j := by
        simp [youngerFrames]
      show (match (youngerFrames arch _ j).findSome? (fun gb => saveSlot arch prog gb.1 gb.2 r) with
        | some a => Loc.slot a | none => Loc.reg r) =
        (match (youngerFrames arch { t with entered := false } j).findSome?
            (fun gb => saveSlot arch prog gb.1 gb.2 r) with
        | some a => Loc.slot a | none => Loc.reg r)
      rw [hy]
  have hle : HeapView.Le (heapView arch prog { t with entered := false })
      (heapView arch prog { t with m := m', func := f, entered := false }) := by
    have : heapView arch prog { t with m := m', func := f, entered := false } =
        heapView arch prog { t with entered := false } := by
      unfold heapView; simp only [hmem, hregs _ hheap]
    rw [this]; exact ⟨fun _ _ h => h, fun _ bs h => ⟨bs, h, List.prefix_refl _⟩⟩
  have hrd : ∀ l, (∀ r, l = .reg r → r ∉ arch.havoc) →
      State.read { t with m := m', func := f, entered := false } l = State.read { t with entered := false } l := by
    intro l hl
    cases l with
    | slot a => simp [State.read, hmem]
    | reg r => exact hregs r (hl r rfl)
  refine edgeKeeps_of_le (hregs _ hctx) rfl rfl rfl hfl hle
    (fun a _ _ => by show m'.mem.read64 _ = _; rw [hmem]) ?_ ?_
    (by unfold ctxWord; show m'.mem.read64 _ = _; rw [hmem])
  · intro i x hi hx
    apply hrd
    intro r hl
    cases x with
    | slot off => simp [lvlLoc, frameLoc] at hl
    | reg r' =>
      unfold lvlLoc at hl
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, frameLoc] at hl
      split at hl
      · cases hl
      · cases hl; exact hreg i r hi hx
  · intro r hr _
    apply hrd
    intro r' hl
    simp only [frameLoc] at hl
    split at hl
    · cases hl
    · cases hl; exact hcsr r hr

/-! ## Indirect tail jumps: `TailPost`, then the x-entry stub's stores

`TailJmpInd` to a compiled function (`tailInd`) is `TailPost` followed by the x-entry's argument
shift (`XEntryPost`): registers off the scratch and argument set kept, memory changed only at the x
registers it stores (`xentryMem`: `ctx.x_regs` and the overflow buffer). -/

/-- A register both the tail jump and the x-entry keep. -/
def TailSafe (arch : MachEv.Arch) (n r : Nat) : Prop :=
  r ∉ arch.havoc ∧ r ∉ arch.cArgs.take n ∧ (arch.cArgs.length < n → r ≠ arch.xScratch) ∧
    r ≠ arch.xScratch2

/-- With the frame down on both sides and the same frames, a caller root's location is the same. -/
theorem frameLoc_down {u u' : State W} (hfr : u'.frames = u.frames) (h1 : u'.entered = false)
    (h2 : u.entered = false) (j : Nat) (base : BitVec 64) (x : FLoc) :
    frameLoc arch prog u' j base x = frameLoc arch prog u j base x := by
  cases x with
  | slot off => rfl
  | reg r =>
    have hy : youngerFrames arch u' j = youngerFrames arch u j := by
      simp [youngerFrames, hfr, h1, h2]
    show (match (youngerFrames arch u' j).findSome? (fun gb => saveSlot arch prog gb.1 gb.2 r) with
      | some a => Loc.slot a | none => Loc.reg r) =
      (match (youngerFrames arch u j).findSome? (fun gb => saveSlot arch prog gb.1 gb.2 r) with
      | some a => Loc.slot a | none => Loc.reg r)
    rw [hy]

/-- **`EdgeKeeps` of `tailInd`** (frame down on both sides). Premises: `ctx`, the caller's register
roots and its CSRs are `TailSafe` (arch facts: callee-saved and pinned registers are neither scratch
nor argument registers), the heap view only grows, and every word the caller sees is apart from the
x registers the stub stores (`ctx.x_regs` and the overflow buffer lie outside the stack and the heap:
`Separated`, `XExtraPlaced`). -/
theorem edgeKeeps_tailInd {s t : State W} {f n : Nat} {m₁ m' : MState} {env : MachConsts}
    {ctxA xeA : BitVec 64} {xw : Nat → BitVec 64}
    (tp : TailPost arch t.m env m₁) (xe : XEntryPost arch abi ctxA xeA xw n m₁ m')
    (hctx : TailSafe arch n arch.ctxReg)
    (hle : HeapView.Le (heapView arch prog (frameView false t))
      (heapView arch prog (frameView false { t with m := m', func := f, entered := false })))
    (hreg : ∀ i r, i ≤ s.frames.length → FLoc.reg r ∈ rowAt prog s i → TailSafe arch n r)
    (hcsr : ∀ r ∈ arch.csrs, TailSafe arch n r)
    (hstk : ∀ a, InStack arch s a → a % 8 = 0 → ∀ j < n - arch.cArgs.length,
      BeamcProofs.Sim.F0.Apart8 (BitVec.ofNat 64 a) (xAddr abi ctxA xeA j))
    (hrt : ∀ i x a, i ≤ s.frames.length → x ∈ rowAt prog s i →
      lvlLoc arch prog (frameView false t) 1 i x = .slot a → ∀ j < n - arch.cArgs.length,
      BeamcProofs.Sim.F0.Apart8 a (xAddr abi ctxA xeA j))
    (hlim : ∀ j < n - arch.cArgs.length, BeamcProofs.Sim.F0.Apart8
      (t.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .stackLimit)) (xAddr abi ctxA xeA j)) :
    EdgeKeeps arch abi prog s (frameView false t)
      (frameView false { t with m := m', func := f, entered := false }) := by
  obtain ⟨htr, htm, -⟩ := tp
  obtain ⟨-, -, hxr, -, hxm, -⟩ := xe
  have hregs : ∀ r, TailSafe arch n r → m'.regs r = t.m.regs r :=
    fun r ⟨h1, h2, h3, h4⟩ => (hxr r h2 h3 (fun _ => h4)).trans (htr r h1)
  have rd : ∀ a, (∀ j < n - arch.cArgs.length, BeamcProofs.Sim.F0.Apart8 a (xAddr abi ctxA xeA j)) →
      m'.mem.read64 a = t.m.mem.read64 a := by
    intro a h
    rw [hxm, xentryMem, BeamcProofs.RouteB.Checker.CalleeCallPost.read64_foldl_write64 a _ _ _ _
      (fun j hj => h j (List.mem_range.mp hj)), htm]
  change EdgeKeeps arch abi prog s { t with entered := false }
    { t with m := m', func := f, entered := false }
  have hrd : ∀ l, (∀ r, l = .reg r → TailSafe arch n r) → (∀ a, l = .slot a →
      ∀ j < n - arch.cArgs.length, BeamcProofs.Sim.F0.Apart8 a (xAddr abi ctxA xeA j)) →
      State.read { t with m := m', func := f, entered := false } l =
        State.read { t with entered := false } l := by
    intro l h1 h2
    cases l with
    | slot a => exact rd a (h2 a rfl)
    | reg r => exact hregs r (h1 r rfl)
  refine edgeKeeps_of_le (hregs _ hctx) rfl rfl rfl (frameLoc_down rfl rfl rfl) hle
    (fun a ha h8 => rd _ (hstk a ha h8)) ?_ ?_ (rd _ hlim)
  · intro i x hi hx
    refine hrd _ (fun r hl => ?_) (fun a hl => hrt i x a hi hx hl)
    cases x with
    | slot off => simp [lvlLoc, frameLoc] at hl
    | reg r' =>
      unfold lvlLoc at hl
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, frameLoc] at hl
      split at hl
      · cases hl
      · cases hl; exact hreg i r hi hx
  · intro r hr _
    have h0 : frameLoc arch prog { t with entered := false } 0 0 (.reg r) = .reg r := by
      simp [frameLoc, youngerFrames]
    rw [h0]
    exact hregs r (hcsr r hr)

/-! ## Runtime calls that collect nothing

A non-collecting runtime call (`rtCall` whose row resumes at the next op and does not collect) keeps
`ctx`, SP, the frames, every CSR, every representation (`ReprKept`), the dictionary and the peers,
and extends the mailbox (`RowSat`). It writes only its row's written slots; the premises place every
word the caller sees outside them. -/

/-- A location `frameLoc` gives for a register is that register (or a save slot). -/
theorem frameLoc_reg_eq {u : State W} {j : Nat} {base : BitVec 64} {x : FLoc} {r : Nat}
    (h : frameLoc arch prog u j base x = .reg r) : x = .reg r := by
  cases x with
  | slot off => simp [frameLoc] at h
  | reg r' =>
    simp only [frameLoc] at h
    split at h
    · cases h
    · cases h; rfl

/-- `WordsKeep` of a list extended at its end, under a view that keeps every representation. -/
theorem wordsKeep_prefix {h h' : HeapView} {ws ws' : List (BitVec 64)}
    (hp : ws'.take ws.length = ws) (hr : ∀ w v, FullRepr h w v → FullRepr h' w v) :
    WordsKeep h h' ws ws' := by
  have he : ws' = ws ++ ws'.drop ws.length := by
    conv_lhs => rw [← List.take_append_drop ws.length ws']
    rw [hp]
  refine ⟨by rw [he]; simp, fun i w v hw r => ⟨w, ?_, hr _ _ r⟩⟩
  have hi : i < ws.length := (List.getElem?_eq_some_iff.mp hw).1
  rw [he, List.getElem?_append_left hi]; exact hw

/-- **`EdgeKeeps` of a non-collecting runtime call** (row resuming at the next op). Premises: the
caller's live stack, its roots' slots and the CSR save slots lie in the callee's live stack, aligned,
outside the row's written slots (the rows write the callee's own outgoing slots only); the stack-limit
bound (`StackLim`, the row's). -/
theorem edgeKeeps_rtCall_nc {runtime : Runtime W} {signals : W → List BeamcProofs.Spec.FullVal → Option BeamcProofs.Spec.FullVal → W → Prop}
    {s t t' : State W} {tr : Trace} {row : AbiRow}
    (rs : RowSat arch abi prog runtime signals row t tr t')
    (hnext : row.resumes = .next) (hnc : row.collects = false)
    (hstk : ∀ a, InStack arch s a → a % 8 = 0 → InStack arch t a ∧ ¬ Written row t.m a)
    (hrt : ∀ i x a, i ≤ s.frames.length → x ∈ rowAt prog s i → lvlLoc arch prog t 1 i x = .slot a →
      InStack arch t a.toNat ∧ a.toNat % 8 = 0 ∧ ¬ Written row t.m a.toNat)
    (hcr : ∀ i r, i ≤ s.frames.length → FLoc.reg r ∈ rowAt prog s i → r ∈ arch.csrs)
    (hcs : ∀ r ∈ arch.csrs, ∀ a, frameLoc arch prog t 0 0 (.reg r) = .slot a →
      InStack arch t a.toNat ∧ a.toNat % 8 = 0 ∧ ¬ Written row t.m a.toNat)
    (hlim : StackLim abi t t') :
    EdgeKeeps arch abi prog s t t' := by
  obtain ⟨hres, -, -, hlo, -, -, -, -, hca, hcx, -, -, hstkR, hcoll, -⟩ := rs
  have hres' : t'.m.pc = t.m.pc + 1 ∧ t'.func = t.func ∧ t'.frames = t.frames ∧
      t'.entered = t.entered ∧ t'.m.regs arch.spReg = t.m.regs arch.spReg := by
    revert hres; rw [hnext]; exact id
  obtain ⟨-, hfn, hfr, hen, hsp⟩ := hres'
  simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hcoll
  obtain ⟨hcsrk, -, hrk, hdict, hpeers, hmb⟩ := hcoll
  have hfl := frameLoc_congr (prog := prog) hfr hen hfn hsp
  have wk : ∀ a, InStack arch t a → a % 8 = 0 → ¬ Written row t.m a →
      t'.m.mem.read64 (BitVec.ofNat 64 a) = t.m.mem.read64 (BitVec.ofNat 64 a) := by
    intro a ha h8 hw
    rcases hstkR hnext a ha h8 with h | h | ⟨h, -⟩
    · exact absurd h hw
    · exact h
    · rw [hnc] at h; cases h
  have wks : ∀ a : BitVec 64, InStack arch t a.toNat ∧ a.toNat % 8 = 0 ∧ ¬ Written row t.m a.toNat →
      t'.m.mem.read64 a = t.m.mem.read64 a := by
    intro a ⟨h1, h2, h3⟩
    have := wk _ h1 h2 h3
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have wkl : ∀ ws, WordsKeep (heapView arch prog t) (heapView arch prog t') ws ws :=
    fun _ => ⟨le_refl _, fun _ w _ hw r => ⟨w, hw, hrk.1 _ _ r⟩⟩
  refine ⟨hcx, hca, fun a ha h8 => .inl (wk a (hstk a ha h8).1 h8 (hstk a ha h8).2), ?_, ?_, ?_, hlim⟩
  · intro i x v hi hx hr
    have hll : lvlLoc arch prog t' 1 i x = lvlLoc arch prog t 1 i x := by
      unfold lvlLoc; simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, hfr]
      exact hfl _ _ _
    rw [hll]
    refine hrk.1 _ _ ?_
    revert hr
    cases hl : lvlLoc arch prog t 1 i x with
    | slot a =>
      intro hr
      show FullRepr _ (t'.m.mem.read64 a) v
      rw [wks a (hrt i x a hi hx hl)]; exact hr
    | reg r =>
      intro hr
      have hx' : x = .reg r := by
        unfold lvlLoc at hl
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at hl
        exact frameLoc_reg_eq hl
      subst hx'
      show FullRepr _ (t'.m.regs r) v
      rw [hcsrk r (hcr i r hi hx)]; exact hr
  · refine ⟨wordsKeep_prefix hmb hrk.1, ?_, ?_, ?_⟩
    · rw [hdict]; exact wkl _
    · rw [hdict]; exact wkl _
    · rw [hpeers]; exact wkl _
  · intro r hr _
    unfold homeCsr; rw [hfl]
    cases hl : frameLoc arch prog t 0 0 (.reg r) with
    | slot a => exact wks a (hcs r hr a hl)
    | reg r' =>
      cases frameLoc_reg_eq hl
      exact hcsrk r hr

/-! ## Runtime calls that collect

A collecting runtime call relocates every machine root of the callee (`Relocated` over
`machRoots t k …`), and those include every root of every caller level at its location seen from the
callee (`lvlLoc_mem_machRoots`: the callee's frames are the caller's with the call's frame on top).
So the caller's roots and process parts are kept by the row itself. The caller's live stack (written
slots and relocated slots both among the caller's own) and the CSR homes (V2 `CSR-HOME`,
`HomesAff.stable`, on #1868 / #1922) are premises. -/

/-- **Every caller root is a machine root of the callee** (at any safepoint `k` of it). -/
theorem lvlLoc_mem_machRoots {s t : State W} {sp : BitVec 64}
    (hfr : t.frames = ⟨s.func, s.m.pc + 1, sp⟩ :: s.frames) {i : Nat} {x : FLoc}
    (hi : i ≤ s.frames.length) (hx : x ∈ rowAt prog s i) (k liveX : Nat)
    (written : CtxField → Bool) :
    lvlLoc arch prog t 1 i x ∈ machRoots arch abi prog t k liveX written := by
  have hfi : ∃ fr, t.frames[i]? = some fr ∧ x ∈ (prog.stackRoots fr.func fr.retOp).getD [] := by
    cases i with
    | zero => exact ⟨_, by rw [hfr]; rfl, by simpa [rowAt] using hx⟩
    | succ j =>
      have hj : j < s.frames.length := by omega
      refine ⟨s.frames[j], by rw [hfr]; simp [hj], ?_⟩
      simpa [rowAt, hj] using hx
  obtain ⟨fr, hfi, hx'⟩ := hfi
  unfold lvlLoc
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, hfi,
    Option.map_some, Option.getD_some]
  unfold machRoots
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨(fr, i), List.mem_zipIdx_iff_getElem?.mpr hfi,
    List.mem_map.mpr ⟨x, hx', rfl⟩⟩

/-- **`EdgeKeeps` of a collecting runtime call** (row resuming at the next op). Proved: the caller's
roots (through `Relocated`, `lvlLoc_mem_machRoots`), the process parts, `ctx`. Premises: the
caller's live stack words lie in the callee's, outside the row's written slots, and a relocated one
is a caller root (`hstk`); the caller's non-root CSRs keep their homes (`hcsr`, V2 `CSR-HOME`); the
stack-limit bound (`hlim`). -/
theorem edgeKeeps_rtCall_coll {runtime : Runtime W}
    {signals : W → List BeamcProofs.Spec.FullVal → Option BeamcProofs.Spec.FullVal → W → Prop}
    {s t t' : State W} {tr : Trace} {row : AbiRow} {sp : BitVec 64}
    (rs : RowSat arch abi prog runtime signals row t tr t')
    (hnext : row.resumes = .next) (hc : row.collects = true)
    (hfr0 : t.frames = ⟨s.func, s.m.pc + 1, sp⟩ :: s.frames)
    (hstk : ∀ a, InStack arch s a → a % 8 = 0 → InStack arch t a ∧ ¬ Written row t.m a ∧
      (Loc.slot (BitVec.ofNat 64 a) ∈ machRoots arch abi prog t (t.m.pc + 1) (row.liveX t.m) row.ctxWrites →
        Loc.slot (BitVec.ofNat 64 a) ∈ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true)))
    (hcsr : ∀ r ∈ arch.csrs, Loc.reg r ∉ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true) →
      homeCsr arch prog t' r = homeCsr arch prog t r)
    (hlim : StackLim abi t t') :
    EdgeKeeps arch abi prog s t t' := by
  obtain ⟨hres, -, -, -, -, -, -, -, hca, hcx, -, -, hstkR, hcoll, -⟩ := rs
  have hres' : t'.m.pc = t.m.pc + 1 ∧ t'.func = t.func ∧ t'.frames = t.frames ∧
      t'.entered = t.entered ∧ t'.m.regs arch.spReg = t.m.regs arch.spReg := by
    revert hres; rw [hnext]; exact id
  obtain ⟨-, hfn, hfr, hen, hsp⟩ := hres'
  simp only [hc, ↓reduceIte] at hcoll
  obtain ⟨⟨hrel, hmb, hd1, hd2, hpe, -⟩, -⟩ := hcoll
  have hfl := frameLoc_congr (prog := prog) hfr hen hfn hsp
  refine ⟨hcx, hca, fun a ha h8 => ?_, ?_, ⟨hmb, hd1, hd2, hpe⟩, hcsr, hlim⟩
  · obtain ⟨hat, hnw, hmap⟩ := hstk a ha h8
    rcases hstkR hnext a hat h8 with h | h | ⟨-, h⟩
    · exact absurd h hnw
    · exact .inl h
    · exact .inr (hmap h)
  · intro i x v hi hx hr
    have hll : lvlLoc arch prog t' 1 i x = lvlLoc arch prog t 1 i x := by
      unfold lvlLoc; simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, hfr]
      exact hfl _ _ _
    rw [hll]
    exact hrel _ (lvlLoc_mem_machRoots hfr0 hi hx _ _ _) v hr

/-! ## `SoFar` along every own edge of the callee

`OwnKeeps` lists, for each kind of `MachEvStep` that keeps the frames, the `EdgeKeeps` it owes
between the two views; each field is discharged by the lemma of its kind above (`edgeKeeps_localOp`,
`edgeKeeps_rtCall_nc` / `_coll`, `edgeKeeps_frameNop`, `edgeKeeps_frameEnter`, `edgeKeeps_frameExit`,
`edgeKeeps_tailFunc`, `edgeKeeps_tailInd`; `trap` moves nothing). `soFar_ownStep` covers every edge:
calls, returns and top-level exits change the frames or need none (the callee has a frame). -/

/-- The `EdgeKeeps` an own edge `t → u'` owes (views through the frame phase `Up s ·`). -/
abbrev OwnEK (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (Up : State W → State W → Bool) (s t u' : State W) : Prop :=
  EdgeKeeps arch abi prog s (frameView (Up s t) t) (frameView (Up s u') u')

/-- **What each kind of own edge owes** (`OwnEK`), given that edge's premises. -/
structure OwnKeeps (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (tbl : MachEv.AbiTable W) (runtime : Runtime W) (Up : State W → State W → Bool)
    (s t : State W) (tr : Trace) (t' : State W) : Prop where
  local_ : ∀ {ops m'}, prog.funcs[t.func]? = some ops → MachStep ops t.m m' →
    OwnEK arch abi prog Up s t { t with m := m' }
  rt : ∀ {c}, tbl.calleeAt prog t.func t.m.pc = some c →
    RowSat arch abi prog runtime tbl.signals (tbl.row c) t tr t' → OwnEK arch abi prog Up s t t'
  nop : ∀ {frame}, (prog.opAt t.func t.m.pc = some (.FrameEnter frame) ∨
      prog.opAt t.func t.m.pc = some (.FrameExit frame)) → frame.val = 0 →
    OwnEK arch abi prog Up s t { t with m := t.m.adv, entered := true }
  enter : ∀ {frame} {m'}, prog.opAt t.func t.m.pc = some (.FrameEnter frame) →
    frame.val ≠ 0 → FrameEnterPost arch (prog.saved arch t.func) frame.val t.m m' →
    OwnEK arch abi prog Up s t { t with m := m', entered := true }
  exit : ∀ {frame} {m'}, prog.opAt t.func t.m.pc = some (.FrameExit frame) →
    frame.val ≠ 0 → FrameExitPost arch (prog.saved arch t.func) frame.val t.m m' →
    OwnEK arch abi prog Up s t { t with m := m' }
  tailF : ∀ {f m'}, prog.opAt t.func t.m.pc = some (.TailJmpFunc f) →
    TailPost arch t.m (prog.consts f.val) m' →
    OwnEK arch abi prog Up s t { t with m := m', func := f.val, entered := false }
  tailI : ∀ {r f m₁ m'}, prog.opAt t.func t.m.pc = some (.TailJmpInd r) →
    prog.funcAt (t.m.regs r.val) = some f → TailPost arch t.m (prog.consts f) m₁ →
    XEntryPost arch abi t.proc.ctxAddr (ctxWord abi t .xExtra) (fun i => xWord abi t i)
      (prog.nparams f) m₁ m' →
    OwnEK arch abi prog Up s t { t with m := m', func := f, entered := false }
  trap : OwnEK arch abi prog Up s t { t with outcome := .fault }

/-- **`CalleeInv`'s `SoFar` along any own edge** (one that keeps the frames, from a callee with a
frame). -/
theorem soFar_ownStep {tbl : MachEv.AbiTable W} {runtime : Runtime W}
    {Up : State W → State W → Bool} {s t t' : State W} {tr : Trace}
    (sf : SoFar arch abi prog s (frameView (Up s t) t))
    (e : MachEvStep arch abi prog tbl runtime t tr t') (hfr : t'.frames = t.frames)
    (hne : t.frames ≠ []) (K : OwnKeeps arch abi prog tbl runtime Up s t tr t') :
    SoFar arch abi prog s (frameView (Up s t') t') := by
  refine soFar_keep sf ?_
  cases e with
  | localOp _ hops ms _ => exact K.local_ hops ms
  | rtCall _ hc _ hrs => exact K.rt hc hrs
  | callFunc => exact absurd hfr (List.cons_ne_self _ _)
  | callInd => exact absurd hfr (List.cons_ne_self _ _)
  | ret _ _ hf =>
    rw [hf] at hfr; exact absurd hfr.symm (List.cons_ne_self _ _)
  | retTop _ _ hf => exact absurd hf hne
  | tailFunc _ hop _ _ tp => exact K.tailF hop tp
  | tailInd _ hop hf _ tp xe => exact K.tailI hop hf tp xe
  | xret _ _ _ hf =>
    rw [hf] at hfr; exact absurd hfr.symm (List.cons_ne_self _ _)
  | xretTop _ _ _ hf => exact absurd hf hne
  | frameNop _ hop h0 => exact K.nop hop h0
  | frameEnter _ hop h0 _ post => exact K.enter hop h0 post
  | frameExit _ hop h0 post => exact K.exit hop h0 post
  | trap => exact K.trap

/-! ## `ROOTS-IN-STACK-CHAIN`: the callers' root slots stay in the live stack along own edges

`RootsInStack` bounds every caller root slot (`frameLoc` of each frame's StackMap row) into
`[SP, stackTop)`. An own edge keeps the frames and the top; SP only goes down, and a location either
is one it had or lands in the live stack (`RootsInStack.of_step`). `frameEnter`'s new save slots lie
in the frame it opens (`RootsInStack.frameEnter`); edges that keep every location keep it
(`RootsInStack.of_frameLoc`). -/

/-- **`RootsInStack` along a step** that keeps the frames and the top, lowers SP or keeps it, and
moves a caller root only into the live stack. -/
theorem RootsInStack.of_step {s s' : State W} (h : RootsInStack arch prog s)
    (fr : s'.frames = s.frames) (top : s'.stackTop = s.stackTop)
    (sp : (s'.m.regs arch.spReg).toNat ≤ (s.m.regs arch.spReg).toNat)
    (hloc : ∀ j base x a, frameLoc arch prog s' j base x = .slot a →
      frameLoc arch prog s j base x = .slot a ∨
        ((s'.m.regs arch.spReg).toNat ≤ a.toNat ∧ a.toNat + 8 ≤ s.stackTop.toNat)) :
    RootsInStack arch prog s' := by
  intro p hp x hx a ha
  rw [fr] at hp
  rw [top]
  rcases hloc _ _ _ _ ha with h1 | h2
  · have := h p hp x hx a h1
    omega
  · exact h2

/-- **`RootsInStack` along a step that keeps every location** (and SP, the frames, the top). -/
theorem RootsInStack.of_frameLoc {s s' : State W} (h : RootsInStack arch prog s)
    (fr : s'.frames = s.frames) (top : s'.stackTop = s.stackTop)
    (sp : s'.m.regs arch.spReg = s.m.regs arch.spReg)
    (hfl : ∀ j base x, frameLoc arch prog s' j base x = frameLoc arch prog s j base x) :
    RootsInStack arch prog s' :=
  RootsInStack.of_step h fr top (by rw [sp]) (fun j base x a ha => .inl (by rw [← hfl]; exact ha))

/-- **`RootsInStack` across `FrameEnter frame`** (nonzero, the frame going up): the callee's new save
slots lie in the frame it opens, below the old SP. Premises: the frame fits under SP
(`MachEvStep.frameEnter`'s room) and below the top, each save slot inside it (`CSR-SLOTS`). -/
theorem RootsInStack.frameEnter {t : State W} {frame : Nat} {m' : MState}
    (h : RootsInStack arch prog { t with entered := false })
    (post : FrameEnterPost arch (prog.saved arch t.func) frame t.m m')
    (hfs : frame = prog.frameSize t.func)
    (room : frame ≤ (t.m.regs arch.spReg).toNat)
    (htop : (t.m.regs arch.spReg).toNat ≤ t.stackTop.toNat)
    (hoff : ∀ k < (prog.saved arch t.func).length,
      arch.csrSaveSlotOffset frame (prog.saved arch t.func).length k + 8 ≤ frame) :
    RootsInStack arch prog { t with m := m', entered := true } := by
  obtain ⟨hsp', -, hsave, -⟩ := post
  have hsp0 := (t.m.regs arch.spReg).isLt
  have hspn : (t.m.regs arch.spReg - BitVec.ofNat 64 frame).toNat =
      (t.m.regs arch.spReg).toNat - frame := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := frame) (by omega)]
    omega
  refine RootsInStack.of_step h rfl rfl ?_ ?_
  · show (m'.regs arch.spReg).toNat ≤ (t.m.regs arch.spReg).toNat
    rw [hsp', hspn]; omega
  · intro j base x a ha
    rcases frameLoc_frameEnter (prog := prog) hsave hsp' hfs j base x with he | ⟨r, a', rfl, h0, h1, -, k, hk, ha'⟩
    · exact .inl (by rw [← he]; exact ha)
    · right
      have haa : a = a' := by rw [h1] at ha; injection ha with e; exact e.symm
      subst haa
      have ho := hoff k hk
      have hat : a.toNat = (t.m.regs arch.spReg).toNat - frame +
          arch.csrSaveSlotOffset frame (prog.saved arch t.func).length k := by
        rw [ha', BitVec.toNat_add, hspn, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (a := arch.csrSaveSlotOffset _ _ _) (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      show (m'.regs arch.spReg).toNat ≤ a.toNat ∧ a.toNat + 8 ≤ t.stackTop.toNat
      rw [hsp', hspn, hat]
      omega

/-! ### The frame-chain form: caller root slots above the callee's entry

Where a caller root lives, seen with the current frame down (`{s with entered := false}`), depends
only on the frames (`frameLoc_down`). `CallerRootsAbove` bounds those slots into
`[entry SP + raPush, stackTop)`: the call establishes it (`CallerRootsAbove.push`, from the caller's
`RootsInStack` / `CurRootsInStack`), every own edge keeps it (`CallerRootsAbove.keep`: same frames,
same top), and at any state whose SP is at or below the callee's entry and whose own save slots
lie in `[SP, stackTop)` it gives `RootsInStack` (`RootsInStack.of_above`), which K2's `ChainHere`
consumes at the next collecting call. -/

/-- **The callers' root slots lie above the callee's entry** (frames only). -/
def CallerRootsAbove (arch : MachEv.Arch) (prog : MachEv.Prog) (s : State W) : Prop :=
  ∀ fr0 rest, s.frames = fr0 :: rest →
    ∀ p ∈ s.frames.zipIdx, ∀ x ∈ (prog.stackRoots p.1.func p.1.retOp).getD [], ∀ a,
      frameLoc arch prog { s with entered := false } p.2 (p.1.sp + BitVec.ofNat 64 arch.raPush) x =
        .slot a →
      (fr0.sp + BitVec.ofNat 64 arch.raPush).toNat ≤ a.toNat ∧ a.toNat + 8 ≤ s.stackTop.toNat

/-- **Own edges keep `CallerRootsAbove`** (same frames, same top). -/
theorem CallerRootsAbove.keep {s s' : State W} (h : CallerRootsAbove arch prog s)
    (fr : s'.frames = s.frames) (top : s'.stackTop = s.stackTop) :
    CallerRootsAbove arch prog s' := by
  intro fr0 rest hf p hp x hx a ha
  rw [fr] at hf hp
  rw [frameLoc_down (prog := prog) (u' := { s' with entered := false }) (u := { s with entered := false }) fr rfl rfl] at ha
  rw [top]
  exact h fr0 rest hf p hp x hx a ha

/-- **`RootsInStack` from `CallerRootsAbove`**: SP at or below the callee's entry body SP, and the
current activation's save slots (once its frame is up) in `[SP, stackTop)`. -/
theorem RootsInStack.of_above {s : State W} {fr0 : MachFrame} {rest : List MachFrame}
    (h : CallerRootsAbove arch prog s) (hf : s.frames = fr0 :: rest)
    (hsp : (s.m.regs arch.spReg).toNat ≤ (fr0.sp + BitVec.ofNat 64 arch.raPush).toNat)
    (hcur : s.entered = true → ∀ r a, saveSlot arch prog s.func (s.m.regs arch.spReg) r = some a →
      (s.m.regs arch.spReg).toNat ≤ a.toNat ∧ a.toNat + 8 ≤ s.stackTop.toNat) :
    RootsInStack arch prog s := by
  intro p hp x hx a ha
  cases x with
  | slot off =>
    have := h fr0 rest hf p hp _ hx a ha
    omega
  | reg r =>
    let g := fun gb : Nat × BitVec 64 => saveSlot arch prog gb.1 gb.2 r
    have hy : youngerFrames arch s p.2 = youngerFrames arch { s with entered := false } p.2 ++
        (if s.entered then [(s.func, s.m.regs arch.spReg)] else []) := by
      simp [youngerFrames]
    change (match (youngerFrames arch s p.2).findSome? g with
      | some a => Loc.slot a | none => Loc.reg r) = .slot a at ha
    rw [hy, List.findSome?_append] at ha
    cases hY : (youngerFrames arch { s with entered := false } p.2).findSome? g with
    | some a' =>
      simp only [hY, Option.some_or] at ha
      injection ha with e
      subst e
      have hd : frameLoc arch prog { s with entered := false } p.2
          (p.1.sp + BitVec.ofNat 64 arch.raPush) (.reg r) = .slot a' := by
        change (match (youngerFrames arch { s with entered := false } p.2).findSome? g with
          | some a => Loc.slot a | none => Loc.reg r) = .slot a'
        rw [hY]
      have := h fr0 rest hf p hp _ hx a' hd
      omega
    | none =>
      rcases Bool.eq_false_or_eq_true s.entered with hen | hen
      · simp only [hY, hen, ↓reduceIte, Option.none_or, List.findSome?_cons, List.findSome?_nil,
          g] at ha
        cases hg : saveSlot arch prog s.func (s.m.regs arch.spReg) r with
        | none => simp [hg] at ha
        | some a' =>
          simp only [hg, Loc.slot.injEq] at ha
          subst ha
          exact hcur hen r _ hg
      · simp [hY, hen] at ha

/-- **The call establishes `CallerRootsAbove`** for the callee (from the caller's `RootsInStack` and
the call's own root slots below `stackTop`, `CurRootsInStack`). -/
theorem CallerRootsAbove.push {s s' : State W}
    (h : RootsInStack arch prog s) (cur : CurRootsInStack arch prog s.m.pc s)
    (fr : s'.frames = ⟨s.func, s.m.pc + 1, s'.m.regs arch.spReg⟩ :: s.frames)
    (sp : (s'.m.regs arch.spReg).toNat + arch.raPush = (s.m.regs arch.spReg).toNat)
    (top : s'.stackTop = s.stackTop) (sen : s.entered = true) :
    CallerRootsAbove arch prog s' := by
  have hsp := (s.m.regs arch.spReg).isLt
  have hbase : s'.m.regs arch.spReg + BitVec.ofNat 64 arch.raPush = s.m.regs arch.spReg := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := arch.raPush) (by omega), sp]
    exact Nat.mod_eq_of_lt hsp
  intro fr0 rest hf p hp x hx a ha
  rw [fr] at hf
  simp only [List.cons.injEq] at hf
  obtain ⟨rfl, rfl⟩ := hf
  show (s'.m.regs arch.spReg + BitVec.ofNat 64 arch.raPush).toNat ≤ a.toNat ∧
    a.toNat + 8 ≤ s'.stackTop.toNat
  rw [hbase]
  rw [fr] at hp
  obtain ⟨⟨f, k⟩, rfl⟩ : ∃ q : MachFrame × Nat, p = q := ⟨p, rfl⟩
  have hk := List.mk_mem_zipIdx_iff_getElem?.mp hp
  rw [top]
  cases k with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    simp only at hx ha
    rw [hbase] at ha
    cases x with
    | reg r =>
      simp [frameLoc, youngerFrames] at ha
    | slot off =>
      simp only [frameLoc, Loc.slot.injEq] at ha
      subst ha
      have hb := cur off hx
      have htop := s.stackTop.isLt
      have hsum : (s.m.regs arch.spReg + BitVec.ofNat 64 off).toNat =
          (s.m.regs arch.spReg).toNat + off := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := off) (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hsum]; omega
  | succ k =>
    simp only [List.getElem?_cons_succ] at hk
    have hmem : (f, k) ∈ s.frames.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hk
    have hy : youngerFrames arch { s' with entered := false } (k + 1) = youngerFrames arch s k := by
      simp [youngerFrames, fr, sen, List.take_succ_cons, List.reverse_cons, hbase]
    have ha' : frameLoc arch prog s k (f.sp + BitVec.ofNat 64 arch.raPush) x = .slot a := by
      cases x with
      | slot off => simpa [frameLoc] using ha
      | reg r => simpa [frameLoc, hy] using ha
    exact h _ hmem x hx a ha'

end BeamcProofs.RouteB.Checker.CalleeSoFar

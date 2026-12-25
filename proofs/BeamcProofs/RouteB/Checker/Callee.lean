import BeamcProofs.RouteB.Checker.CallContract

/-!
# What a callee's run keeps of its caller (P1)

The machine half of the callee contract `CalleeOk` (`Checker/CallContract.lean`), from a call edge out of a
state `s` (`CallSite`) to the op after the call:

* `SoFar s t`: what the callee's state `t` has kept of its caller at `s`: `ctx`, the caller's live stack, the roots of
  every caller level, the process parts, the caller's non-root CSRs and the stack bound;
* `stack_callBack`, `csr_callBack`: an inner call's `CallBack` keeps the stack and the CSRs, from the frame geometry
  `CallGeo` at the inner call site;
* `exit_callBack`: the return edge gives the call's `CallBack` and `StackLim`, from `SoFar` and `ExitGeo`.

`CallGeo` and `ExitGeo` are proved in `Checker/CalleeFrame.lean`. The induction over a run's calls is the whole
program's walk: it carries these facts from one boundary to the next (`Checker/CalleeRun.lean`).
-/

namespace BeamcProofs.RouteB.Checker.Callee

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.RouteB.Checker.CallContract

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {tbl : MachEv.AbiTable W} {runtime : Runtime W}

/-- A call site of a compiled function: `CallFunc f` with no thunk, or `CallInd`. -/
def CallSite (prog : MachEv.Prog) (tbl : MachEv.AbiTable W) (s : State W) : Prop :=
  (∃ f sp, prog.opAt s.func s.m.pc = some (.CallFunc f sp) ∧ tbl.thunkOf f.val = none) ∨
  ∃ r sp, prog.opAt s.func s.m.pc = some (.CallInd r sp) ∧ prog.funcAt (s.m.regs r.val) ≠ none

/-- **The edge out of a call site pushes the frame of the op after it**, with no trace. -/
theorem callSite_step {s : State W} {tr : Trace} {s₁ : State W} (site : CallSite prog tbl s)
    (e : MachEvStep arch abi prog tbl runtime s tr s₁) :
    tr = [] ∧ ∃ sp, s₁.frames = ⟨s.func, s.m.pc + 1, sp⟩ :: s.frames := by
  have nl : ∀ ops m', prog.funcs[s.func]? = some ops → MachStep ops s.m m' → False := by
    intro ops m' hops ms
    rcases site with ⟨f, sp, hop, -⟩ | ⟨r, sp, hop, -⟩ <;>
      (cases ms <;> simp_all [MachEv.Prog.opAt])
  cases e with
  | localOp _ hops ms _ => exact (nl _ _ hops ms).elim
  | rtCall _ hc =>
    exfalso
    rcases site with ⟨f, sp, hop, hth⟩ | ⟨r, sp, hop, -⟩
    · simp [MachEv.AbiTable.calleeAt, hop, hth] at hc
    · simp [MachEv.AbiTable.calleeAt, hop] at hc
  | callFunc => exact ⟨rfl, _, rfl⟩
  | callInd => exact ⟨rfl, _, rfl⟩
  | callXret _ hop' hx hnone =>
    exfalso
    rcases site with ⟨f, sp, hop, -⟩ | ⟨r, sp, hop, hfn⟩
    · rw [hop] at hop'; cases hop'
    · rw [hop] at hop'; cases hop'; exact hfn (by rw [hx]; exact hnone)
  | _ => exfalso; rcases site with ⟨f, sp, hop, -⟩ | ⟨r, sp, hop, -⟩ <;> simp_all

/-- **What an edge does to the frames**: keeps them, pushes one, pops the top one (resuming at its
return op), or (a restart row) empties them at op `0`. -/
theorem frames_step {s : State W} {tr : Trace} {s' : State W}
    (e : MachEvStep arch abi prog tbl runtime s tr s') :
    s'.frames = s.frames ∨ (∃ fr, s'.frames = fr :: s.frames) ∨
      (∃ fr, s.frames = fr :: s'.frames ∧ s'.func = fr.func ∧ s'.m.pc = fr.retOp) ∨
      (s'.frames = [] ∧ s'.m.pc = 0 ∧
        ∃ c, tbl.calleeAt prog s.func s.m.pc = some c ∧ (tbl.row c).resumes = .restart) := by
  cases e with
  | rtCall _ hc _ h =>
    unfold RowSat at h
    obtain ⟨hres, -⟩ := h
    split at hres
    · exact .inl hres.2.2.1
    · exact .inl hres.2.2.1
    · exact .inr (.inr (.inr ⟨hres.2.1, hres.1, _, hc, ‹_›⟩))
  | callFunc => exact .inr (.inl ⟨_, rfl⟩)
  | callInd => exact .inr (.inl ⟨_, rfl⟩)
  | ret _ _ hfr _ _ post => exact .inr (.inr (.inl ⟨_, hfr, rfl, post.2.2.2.1⟩))
  | xret _ _ _ hfr _ _ post => exact .inr (.inr (.inl ⟨_, hfr, rfl, post.2.2.2.1⟩))
  | _ => exact .inl rfl

/-- **Leaving a deeper call** (well-bracketed runs): a run inside depth `d` from a state whose frames
end in `base` (`d' + 1` frames) to a state of at most `d'` frames first reaches `d'` frames or fewer
at a state `u` that popped `base`'s top frame (at its return op) or that a restart row emptied. -/
/-! ## What the callee has kept of its caller -/

/-- The roots row of level `i` of `s`'s activations (`0`: the current one at the op after its
call; `j + 1`: the caller frame `s.frames[j]` at its return op). -/
def rowAt (prog : MachEv.Prog) (s : State W) : Nat → List FLoc
  | 0 => (prog.stackRoots s.func (s.m.pc + 1)).getD []
  | j + 1 => ((s.frames[j]?).bind fun fr => prog.stackRoots fr.func fr.retOp).getD []

/-- **Where root `x` of level `i` lives in `u`**, whose frames are `e` frames on top of the
activation's (`e = 0`: in the caller itself; `e = 1`: in its callee's own frame): the current
activation's root on SP, else a caller frame's root through `frameLoc` (a CSR root in the save
slot of the first younger frame that saved it, else in the register). -/
def lvlLoc (arch : MachEv.Arch) (prog : MachEv.Prog) (u : State W) (e i : Nat) (x : FLoc) : Loc :=
  if i + e = 0 then FLoc.at (u.m.regs arch.spReg) x
  else frameLoc arch prog u (i + e - 1)
    (((u.frames[i + e - 1]?).map fun fr => fr.sp + BitVec.ofNat 64 arch.raPush).getD 0) x

/-- **The home of the caller's CSR `r`** in its callee's own frame: the callee's save slot once its
prologue saved `r`, else `Reg r` (checker rule 12-15 17:55: `Csr(r)` survives a collection at its
home only). -/
def homeCsr (arch : MachEv.Arch) (prog : MachEv.Prog) (t : State W) (r : Nat) : BitVec 64 :=
  t.read (frameLoc arch prog t 0 0 (.reg r))

/-- **The roots of `s`'s levels as one move** (`MachEv.RelocFn`'s form, seen from a callee): the word `w i x` that
root `x` of level `i` has become is one function of the word it was at `s`, the same for every root, and the identity
on immediates. Stated of the roots that are immediates or represent a value, as `RelocFn` is. -/
def RootsMoved (arch : MachEv.Arch) (prog : MachEv.Prog) (s : State W) (w : Nat → FLoc → BitVec 64) : Prop :=
  ∃ g : BitVec 64 → BitVec 64, (∀ a, a &&& 3#64 = 3#64 → g a = a) ∧
    ∀ i x, i ≤ s.frames.length → x ∈ rowAt prog s i →
      (s.read (lvlLoc arch prog s 0 i x) &&& 3#64 = 3#64 ∨
        ∃ v, FullRepr (heapView arch prog s) (s.read (lvlLoc arch prog s 0 i x)) v) →
      w i x = g (s.read (lvlLoc arch prog s 0 i x))

/-- Nothing moved. -/
theorem RootsMoved.refl (s : State W) :
    RootsMoved arch prog s fun i x => s.read (lvlLoc arch prog s 0 i x) :=
  ⟨id, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- The same words at the roots. -/
theorem RootsMoved.congr {s : State W} {w w' : Nat → FLoc → BitVec 64} (h : RootsMoved arch prog s w)
    (e : ∀ i x, i ≤ s.frames.length → x ∈ rowAt prog s i → w' i x = w i x) : RootsMoved arch prog s w' := by
  obtain ⟨g, g3, gw⟩ := h
  exact ⟨g, g3, fun i x hi hx hv => (e i x hi hx).trans (gw i x hi hx hv)⟩

/-- **A collection after the moves so far** is one move: `g'`, given at the words that are immediates or represent a
value in the view `H` it starts from, where the moved words represent what they did (`repr`). -/
theorem RootsMoved.trans {s : State W} {w w' : Nat → FLoc → BitVec 64} (h : RootsMoved arch prog s w) {H : HeapView}
    (repr : ∀ i x v, i ≤ s.frames.length → x ∈ rowAt prog s i →
      FullRepr (heapView arch prog s) (s.read (lvlLoc arch prog s 0 i x)) v → FullRepr H (w i x) v)
    (next : ∃ g' : BitVec 64 → BitVec 64, (∀ a, a &&& 3#64 = 3#64 → g' a = a) ∧
      ∀ i x, i ≤ s.frames.length → x ∈ rowAt prog s i →
        (w i x &&& 3#64 = 3#64 ∨ ∃ v, FullRepr H (w i x) v) → w' i x = g' (w i x)) :
    RootsMoved arch prog s w' := by
  obtain ⟨g, g3, gw⟩ := h
  obtain ⟨g', g3', gw'⟩ := next
  refine ⟨fun a => g' (g a), fun a ha => ?_, fun i x hi hx hv => ?_⟩
  · show g' (g a) = a
    rw [g3 a ha, g3' a ha]
  · have e := gw i x hi hx hv
    show w' i x = g' (g (s.read (lvlLoc arch prog s 0 i x)))
    rw [← e]
    refine gw' i x hi hx ?_
    rcases hv with h3 | ⟨v, hv⟩
    · exact .inl (by rw [e, g3 _ h3]; exact h3)
    · exact .inr ⟨v, repr i x v hi hx hv⟩

/-- **The slot roots of `s`'s levels read the same** at `t` and at `t'`. -/
def SameRoots (arch : MachEv.Arch) (prog : MachEv.Prog) (s t t' : State W) : Prop :=
  ∀ i x b, i ≤ s.frames.length → x ∈ rowAt prog s i → lvlLoc arch prog s 0 i x = .slot b →
    t'.m.mem.read64 b = t.m.mem.read64 b

theorem SameRoots.of_mem {s t t' : State W} (h : t'.m.mem = t.m.mem) : SameRoots arch prog s t t' :=
  fun _ _ _ _ _ _ => by rw [h]

theorem SameRoots.trans {s t u v : State W} (h : SameRoots arch prog s t u) (h' : SameRoots arch prog s u v) :
    SameRoots arch prog s t v :=
  fun i x b hi hx hl => (h' i x b hi hx hl).trans (h i x b hi hx hl)

/-- **What the callee has kept of its caller so far** (the `CallBack` clauses that hold at every
state of the callee's own frame, P1 12-15): `ctx` kept, every word of the caller's live stack
unchanged or a slot root, every root of every caller level still representing its value **at its
location seen from the callee** (`lvlLoc` with one frame more: a CSR root moves to the callee's save
slot once saved; the callee's collections relocate it there through `machRoots`' outer frames), the
process parts kept, the caller's non-root CSRs unchanged at their home, the stack-limit bound, and the caller's
roots moved as one function (`move`).
The callee's summary row writes every `ctx` word (Fable P1-2: it raises, grows its stack, calls
`OSBODY` rows), so no `ctx` word is kept and none is a root (`machRoots … (fun _ => true)`). At the
return edge (`e = 0` again) these are the `CallBack` of that collecting row. -/
structure SoFar (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (s t : State W) : Prop where
  ctx : t.m.regs arch.ctxReg = s.m.regs arch.ctxReg
  ctxAddr : t.proc.ctxAddr = s.proc.ctxAddr
  stack : ∀ a, InStack arch s a → a % 8 = 0 →
    t.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) ∨
    Loc.slot (BitVec.ofNat 64 a) ∈ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true)
  roots : ∀ i x v, i ≤ s.frames.length → x ∈ rowAt prog s i →
    FullRepr (heapView arch prog s) (s.read (lvlLoc arch prog s 0 i x)) v →
    FullRepr (heapView arch prog t) (t.read (lvlLoc arch prog t 1 i x)) v
  procs : WordsKeep (heapView arch prog s) (heapView arch prog t) s.proc.mailbox t.proc.mailbox ∧
    WordsKeep (heapView arch prog s) (heapView arch prog t) (s.proc.dict.map Prod.fst) (t.proc.dict.map Prod.fst) ∧
    WordsKeep (heapView arch prog s) (heapView arch prog t) (s.proc.dict.map Prod.snd) (t.proc.dict.map Prod.snd) ∧
    WordsKeep (heapView arch prog s) (heapView arch prog t) s.proc.peers t.proc.peers
  csr : ∀ r ∈ arch.csrs, Loc.reg r ∉ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true) →
    homeCsr arch prog t r = s.m.regs r
  slim : StackLim abi s t
  move : RootsMoved arch prog s fun i x => t.read (lvlLoc arch prog t 1 i x)

/-- `StackLim` composes. -/
theorem stackLim_trans {abi : MachEv.Abi} {s t u : State W} (h₁ : StackLim abi s t)
    (h₂ : StackLim abi t u) : StackLim abi s u := fun h => by
  obtain ⟨e1, l1, u1⟩ := h₁ h
  obtain ⟨e2, l2, u2⟩ := h₂ (by rw [e1]; exact l1)
  exact ⟨e2.trans e1, by rw [e1] at l2; exact l2, le_trans u2 u1⟩

theorem wordsKeep_trans {h₁ h₂ h₃ : HeapView} {a b c : List (BitVec 64)}
    (k₁ : WordsKeep h₁ h₂ a b) (k₂ : WordsKeep h₂ h₃ b c) : WordsKeep h₁ h₃ a c := by
  refine ⟨k₁.1.trans k₂.1, fun i w v ha hr => ?_⟩
  obtain ⟨w', hb, hr'⟩ := k₁.2 i w v ha hr
  exact k₂.2 i w' v hb hr'

/-- **The activation's frame is up, or it saves no CSR.** A frameless function never emits
`FrameEnter` (`segprod` refuses `FrameEnter 0`), so at its first call `entered` is still `false`
(`MachEv.CallSiteOk`: `entered ∨ frameSize = 0`); its save area is empty (the certificate: no saved
CSR without a frame), so `entered` changes no root's location (`saveSlot_nil`). -/
def FrameUp (arch : MachEv.Arch) (prog : MachEv.Prog) (s : State W) : Prop :=
  s.entered = true ∨ prog.saved arch s.func = []

/-- A function that saves no CSR has no save slot. -/
theorem saveSlot_nil {g : Nat} (h : prog.saved arch g = []) (sp : BitVec 64) (r : Nat) :
    saveSlot arch prog g sp r = none := by
  simp [saveSlot, h]

/-- A state with the same frames, function, SP and frame status (which counts only when the function
saves a CSR) reads every level root at the same location. -/
theorem lvlLoc_congr {u u' : State W} (fr : u'.frames = u.frames) (fn : u'.func = u.func)
    (sp : u'.m.regs arch.spReg = u.m.regs arch.spReg)
    (en : u'.entered = u.entered ∨ prog.saved arch u.func = []) (e i : Nat)
    (x : FLoc) : lvlLoc arch prog u' e i x = lvlLoc arch prog u e i x := by
  rcases en with en | en
  · cases x <;> simp [lvlLoc, frameLoc, youngerFrames, FLoc.at, fr, fn, sp, en]
  · have n := saveSlot_nil (arch := arch) (prog := prog) en
    cases x with
    | slot off => simp [lvlLoc, frameLoc, FLoc.at, fr, sp]
    | reg r =>
      cases h : u.entered <;> cases h' : u'.entered <;>
        simp [lvlLoc, frameLoc, youngerFrames, FLoc.at, fr, fn, h, h', n, List.findSome?_append]

/-- **A caller level's root is a root at the callee's own call sites**: level `i` of `s` is the
callee's caller frame `i` (`0`: the frame the call pushed). -/
theorem lvlLoc_mem_machRoots {s t : State W} {sp : BitVec 64} {k liveX : Nat}
    {written : CtxField → Bool} (hfr : t.frames = ⟨s.func, s.m.pc + 1, sp⟩ :: s.frames) {i : Nat}
    {x : FLoc} (hi : i ≤ s.frames.length) (hx : x ∈ rowAt prog s i) :
    lvlLoc arch prog t 1 i x ∈ machRoots arch abi prog t k liveX written := by
  have hlt : i < t.frames.length := by rw [hfr, List.length_cons]; omega
  obtain ⟨fr, hfi⟩ : ∃ fr, t.frames[i]? = some fr := ⟨_, List.getElem?_eq_getElem hlt⟩
  have hrow : x ∈ (prog.stackRoots fr.func fr.retOp).getD [] := by
    cases i with
    | zero =>
      rw [hfr] at hfi; simp only [List.getElem?_cons_zero, Option.some.injEq] at hfi
      subst hfi; simpa [rowAt] using hx
    | succ j =>
      rw [hfr] at hfi; simp only [List.getElem?_cons_succ] at hfi
      simpa [rowAt, hfi] using hx
  have hloc : lvlLoc arch prog t 1 i x =
      frameLoc arch prog t i (fr.sp + BitVec.ofNat 64 arch.raPush) x := by
    simp [lvlLoc, hfi]
  rw [hloc]
  simp only [machRoots, List.mem_append, List.mem_flatMap, List.mem_map]
  exact .inl (.inl (.inr ⟨(fr, i), List.mem_zipIdx_iff_getElem?.mpr hfi, x, hrow, rfl⟩))

/-- **The frames younger than caller frame `j + 1`, seen from the callee**: those younger than frame `j` seen from the
caller, then the callee's own when it is up. -/
theorem younger_succ {s t : State W} {sp : BitVec 64}
    (hfr : t.frames = ⟨s.func, s.m.pc + 1, sp⟩ :: s.frames) (sen : FrameUp arch prog s)
    (hsp : sp + BitVec.ofNat 64 arch.raPush = s.m.regs arch.spReg) (j r : Nat) :
    (youngerFrames arch t (j + 1)).findSome? (fun gb => saveSlot arch prog gb.1 gb.2 r) =
      ((youngerFrames arch s j).findSome? (fun gb => saveSlot arch prog gb.1 gb.2 r)).or
        ((if t.entered then [(t.func, t.m.regs arch.spReg)] else []).findSome?
          (fun gb => saveSlot arch prog gb.1 gb.2 r)) := by
  rcases sen with sen | sen
  · have hy0 : youngerFrames arch t (j + 1) = youngerFrames arch s j ++
        (if t.entered then [(t.func, t.m.regs arch.spReg)] else []) := by
      simp [youngerFrames, hfr, List.take_succ_cons, sen, hsp]
    rw [hy0, List.findSome?_append]
  · have n := saveSlot_nil (arch := arch) (prog := prog) sen
    cases h : s.entered <;>
      simp [youngerFrames, hfr, List.take_succ_cons, h, n, List.findSome?_append]

/-- **Caller frame `j + 1` seen from the callee** is caller frame `j` seen from the caller, but for
a CSR root that no frame up to the caller saved and the callee's prologue did: that one is in the
callee's save slot. -/
theorem frameLoc_succ {s t : State W} {sp : BitVec 64}
    (hfr : t.frames = ⟨s.func, s.m.pc + 1, sp⟩ :: s.frames) (sen : FrameUp arch prog s)
    (hsp : sp + BitVec.ofNat 64 arch.raPush = s.m.regs arch.spReg) (j : Nat) (base : BitVec 64)
    (x : FLoc) :
    frameLoc arch prog t (j + 1) base x = frameLoc arch prog s j base x ∨
      ∃ r b, x = .reg r ∧ frameLoc arch prog t (j + 1) base x = .slot b ∧ t.entered = true ∧
        saveSlot arch prog t.func (t.m.regs arch.spReg) r = some b ∧
        frameLoc arch prog s j base x = .reg r := by
  cases x with
  | slot off => exact .inl rfl
  | reg r =>
    have hy := younger_succ (prog := prog) hfr sen hsp j r
    simp only [frameLoc, hy]
    cases h : (youngerFrames arch s j).findSome? (fun gb => saveSlot arch prog gb.1 gb.2 r) with
    | some b => exact .inl rfl
    | none =>
      cases ten : t.entered with
      | false => exact .inl (by simp)
      | true =>
        cases hs : saveSlot arch prog t.func (t.m.regs arch.spReg) r with
        | none => exact .inl (by simp [hs])
        | some b => exact .inr ⟨r, b, rfl, by simp [hs], rfl, hs, by simp [frameLoc, h]⟩

/-- Caller frame `0` seen from the callee: the caller's own activation, but for a CSR root the
callee's prologue saved. -/
theorem frameLoc_zero {s t : State W} {sp : BitVec 64}
    (hsp : sp + BitVec.ofNat 64 arch.raPush = s.m.regs arch.spReg) (x : FLoc) :
    frameLoc arch prog t 0 (sp + BitVec.ofNat 64 arch.raPush) x =
        FLoc.at (s.m.regs arch.spReg) x ∨
      ∃ r b, x = .reg r ∧ frameLoc arch prog t 0 (sp + BitVec.ofNat 64 arch.raPush) x = .slot b ∧
        t.entered = true ∧ saveSlot arch prog t.func (t.m.regs arch.spReg) r = some b := by
  cases x with
  | slot off => exact .inl (by simp [frameLoc, FLoc.at, hsp])
  | reg r =>
    cases ten : t.entered with
    | false => exact .inl (by simp [frameLoc, FLoc.at, youngerFrames, ten])
    | true =>
      cases hs : saveSlot arch prog t.func (t.m.regs arch.spReg) r with
      | none => exact .inl (by simp [frameLoc, FLoc.at, youngerFrames, ten, hs])
      | some b => exact .inr ⟨r, b, rfl, by simp [frameLoc, youngerFrames, ten, hs], rfl, hs⟩

/-- **A caller level's root that is in a slot stays there**, seen from the callee. -/
theorem lvlLoc_slot {s t : State W} {sp : BitVec 64}
    (hfr : t.frames = ⟨s.func, s.m.pc + 1, sp⟩ :: s.frames) (sen : FrameUp arch prog s)
    (hsp : sp + BitVec.ofNat 64 arch.raPush = s.m.regs arch.spReg) {i : Nat} (hi : i ≤ s.frames.length)
    {x : FLoc} {b : BitVec 64} (h : lvlLoc arch prog s 0 i x = .slot b) :
    lvlLoc arch prog t 1 i x = .slot b := by
  cases i with
  | zero =>
    have hl : lvlLoc arch prog t 1 0 x = frameLoc arch prog t 0 (sp + BitVec.ofNat 64 arch.raPush) x := by
      simp [lvlLoc, hfr]
    have hs : lvlLoc arch prog s 0 0 x = FLoc.at (s.m.regs arch.spReg) x := by simp [lvlLoc]
    rw [hs] at h
    rw [hl]
    rcases frameLoc_zero (prog := prog) (t := t) hsp x with e | ⟨r, b', hx, -⟩
    · rw [e, h]
    · rw [hx] at h; simp [FLoc.at] at h
  | succ j =>
    obtain ⟨fr, hj⟩ : ∃ fr, s.frames[j]? = some fr := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hl : lvlLoc arch prog t 1 (j + 1) x =
        frameLoc arch prog t (j + 1) (fr.sp + BitVec.ofNat 64 arch.raPush) x := by
      simp [lvlLoc, hfr, hj]
    have hs : lvlLoc arch prog s 0 (j + 1) x =
        frameLoc arch prog s j (fr.sp + BitVec.ofNat 64 arch.raPush) x := by
      simp [lvlLoc, hj]
    rw [hs] at h
    rw [hl]
    rcases frameLoc_succ (prog := prog) (t := t) hfr sen hsp j (fr.sp + BitVec.ofNat 64 arch.raPush) x with
      e | ⟨r, b', -, -, -, -, e⟩
    · rw [e, h]
    · rw [e] at h; cases h

/-- Only a register root is in a register. -/
theorem lvlLoc_reg {s : State W} {i r : Nat} {x : FLoc} (h : lvlLoc arch prog s 0 i x = .reg r) : x = .reg r := by
  cases x with
  | slot off =>
    cases i with
    | zero => simp [lvlLoc, FLoc.at] at h
    | succ j => simp [lvlLoc, frameLoc] at h
  | reg q =>
    cases i with
    | zero => simpa [lvlLoc, FLoc.at] using h
    | succ j =>
      rw [lvlLoc, if_neg (by omega)] at h
      simp only [frameLoc] at h
      split at h
      · cases h
      · cases h; rfl

/-- **A caller level's root that is in its register** is, seen from the callee, at the register's home in the callee's
frame (`homeCsr`). -/
theorem lvlLoc_home {s t : State W} {sp : BitVec 64}
    (hfr : t.frames = ⟨s.func, s.m.pc + 1, sp⟩ :: s.frames) (sen : FrameUp arch prog s)
    (hsp : sp + BitVec.ofNat 64 arch.raPush = s.m.regs arch.spReg) {i r : Nat}
    (h : lvlLoc arch prog s 0 i (.reg r) = .reg r) :
    lvlLoc arch prog t 1 i (.reg r) = frameLoc arch prog t 0 0 (.reg r) := by
  cases i with
  | zero => rfl
  | succ j =>
    have hn : (youngerFrames arch s j).findSome? (fun gb => saveSlot arch prog gb.1 gb.2 r) = none := by
      rw [lvlLoc, if_neg (by omega)] at h
      change (match (youngerFrames arch s j).findSome? (fun gb => saveSlot arch prog gb.1 gb.2 r) with
        | some a => Loc.slot a
        | none => Loc.reg r) = Loc.reg r at h
      cases hy : (youngerFrames arch s j).findSome? (fun gb => saveSlot arch prog gb.1 gb.2 r) with
      | none => rfl
      | some a => rw [hy] at h; cases h
    have hy := younger_succ (prog := prog) (t := t) hfr sen hsp j r
    rw [hn, Option.none_or] at hy
    rw [lvlLoc, if_neg (by omega)]
    change (match (youngerFrames arch t (j + 1)).findSome? (fun gb => saveSlot arch prog gb.1 gb.2 r) with
      | some a => Loc.slot a
      | none => Loc.reg r) = _
    rw [hy]
    rfl

/-- **The caller's stack across an inner call** (proved from the frame geometry): a word of the
caller's live stack that the callee kept so far stays kept, or is a root of the caller, given that
the callee's own roots and save slots lie outside the caller's stack, and so do the `ctx` words the
row does not write (`noCtx`; a compiled callee's summary row writes them all). -/
theorem stack_callBack {row : AbiRow} {s t t' : State W} {sp : BitVec 64}
    (noCtx : ∀ f, CtxReal abi f → row.ctxWrites f = false →
      ¬ InStack arch t (t.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat)
    (noW : ∀ m, row.writtenSlots m = [])
    (hfr : t.frames = ⟨s.func, s.m.pc + 1, sp⟩ :: s.frames) (sen : FrameUp arch prog s)
    (hsp : sp + BitVec.ofNat 64 arch.raPush = s.m.regs arch.spReg)
    (inT : ∀ a, InStack arch s a → InStack arch t a)
    (own : ∀ x ∈ (prog.stackRoots t.func (t.m.pc + 1)).getD [], ∀ a, InStack arch s a →
      FLoc.at (t.m.regs arch.spReg) x ≠ .slot (BitVec.ofNat 64 a))
    (save : ∀ r b, t.entered = true → saveSlot arch prog t.func (t.m.regs arch.spReg) r = some b →
      ∀ a, InStack arch s a → b ≠ BitVec.ofNat 64 a)
    (sf : ∀ a, InStack arch s a → a % 8 = 0 →
      t.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) ∨
      Loc.slot (BitVec.ofNat 64 a) ∈ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true))
    (cb : CallBack arch abi prog row t t') :
    ∀ a, InStack arch s a → a % 8 = 0 →
      t'.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) ∨
      Loc.slot (BitVec.ofNat 64 a) ∈ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true) := by
  intro a ha h8
  rcases sf a ha h8 with keep | root
  swap; · exact .inr root
  rcases cb.stack a (inT a ha) h8 with ⟨base, len, hw, -⟩ | same | ⟨-, hr⟩
  · simp [noW] at hw
  · exact .inl (same.trans keep)
  · have ctxCase : ∀ f, CtxReal abi f → row.ctxWrites f = false →
        Loc.slot (t.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)) = .slot (BitVec.ofNat 64 a) →
        False := fun f real hw e => by
      simp only [Loc.slot.injEq] at e
      refine noCtx f real hw ?_
      have hlt : a < 2 ^ 64 := by have := s.stackTop.isLt; have := ha.2; omega
      rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      exact inT a ha
    simp only [machRoots, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter] at hr
    rcases hr with ((⟨x, hx, e⟩ | ⟨⟨fr, j⟩, hz, x, hx, e⟩) | ⟨f, ⟨hf, hw⟩, e⟩) | ⟨i, ⟨hi, hw⟩, e⟩
    · exact (own x hx a ha e).elim
    · have hj := List.mem_zipIdx_iff_getElem?.mp hz
      cases j with
      | zero =>
        rw [hfr] at hj
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        rcases frameLoc_zero (prog := prog) (t := t) hsp x with h | ⟨r, b, -, hb, ten, hs⟩
        · rw [h] at e
          right
          simp only [machRoots, List.mem_append, List.mem_map, List.mem_flatMap]
          exact .inl (.inl (.inl ⟨x, hx, e⟩))
        · rw [hb] at e
          exact (save r b ten hs a ha (by simpa using e)).elim
      | succ j =>
        rw [hfr] at hj
        simp only [List.getElem?_cons_succ] at hj
        rcases frameLoc_succ (prog := prog) hfr sen hsp j (fr.sp + BitVec.ofNat 64 arch.raPush) x with
          h | ⟨r, b, -, hb, ten, hs, -⟩
        · rw [h] at e
          right
          simp only [machRoots, List.mem_append, List.mem_map, List.mem_flatMap]
          exact .inl (.inl (.inr ⟨(fr, j), List.mem_zipIdx_iff_getElem?.mpr hj, x, hx, e⟩))
        · rw [hb] at e
          exact (save r b ten hs a ha (by simpa using e)).elim
    · have real : CtxReal abi f := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> trivial
      exact (ctxCase f real (by simpa using hw) e).elim
    · have real : CtxReal abi (.xReg i) := by
        simp only [List.mem_range] at hi
        show i < abi.xRegs
        omega
      exact (ctxCase _ real (by simpa using hw) e).elim


/-- The home of CSR `r` in a callee's frame that is up: its save slot if the callee saves `r`. -/
theorem homeCsr_eq {u : State W} (en : FrameUp arch prog u) (r : Nat) :
    homeCsr arch prog u r = (match saveSlot arch prog u.func (u.m.regs arch.spReg) r with
      | some b => u.m.mem.read64 b
      | none => u.m.regs r) := by
  unfold homeCsr
  rcases en with en | en
  · cases h : saveSlot arch prog u.func (u.m.regs arch.spReg) r <;>
      simp [frameLoc, youngerFrames, en, h, State.read]
  · have n := saveSlot_nil (arch := arch) (prog := prog) en
    cases h : u.entered <;> simp [frameLoc, youngerFrames, h, n, State.read]

/-- **The caller's non-root CSRs across an inner call** (proved from the frame geometry): the callee
keeps a CSR root only once it saved it, its save slots lie in its live stack, and the save slot of
a CSR that is no root of the caller is no root at the inner call. -/
theorem csr_callBack {row : AbiRow} {s t t' : State W} {sp : BitVec 64} (hc : row.collects = true)
    (noW : ∀ m, row.writtenSlots m = [])
    (hfr : t.frames = ⟨s.func, s.m.pc + 1, sp⟩ :: s.frames) (sen : FrameUp arch prog s)
    (hsp : sp + BitVec.ofNat 64 arch.raPush = s.m.regs arch.spReg) (ten : FrameUp arch prog t)
    (ownCsr : ∀ r, FLoc.reg r ∈ (prog.stackRoots t.func (t.m.pc + 1)).getD [] →
      saveSlot arch prog t.func (t.m.regs arch.spReg) r ≠ none)
    (saveIn : ∀ r b, saveSlot arch prog t.func (t.m.regs arch.spReg) r = some b →
      InStack arch t b.toNat ∧ b.toNat % 8 = 0)
    (saveNotRoot : ∀ r b, saveSlot arch prog t.func (t.m.regs arch.spReg) r = some b →
      Loc.reg r ∉ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true) →
      Loc.slot b ∉ machRoots arch abi prog t (t.m.pc + 1) (row.liveX t.m) row.ctxWrites)
    (cb : CallBack arch abi prog row t t') :
    ∀ r ∈ arch.csrs, Loc.reg r ∉ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true) →
      homeCsr arch prog t' r = homeCsr arch prog t r := by
  intro r hr hnr
  rw [homeCsr_eq (ten.imp cb.entered fun h => by rw [cb.func]; exact h), homeCsr_eq ten, cb.func, cb.sp]
  cases hs : saveSlot arch prog t.func (t.m.regs arch.spReg) r with
  | some b =>
    simp only
    obtain ⟨hin, h8⟩ := saveIn r b hs
    rcases cb.stack b.toNat hin h8 with ⟨base, len, hw, -⟩ | same | ⟨-, hroot⟩
    · simp [noW] at hw
    · simpa using same
    · exact (saveNotRoot r b hs hnr (by simpa using hroot)).elim
  | none =>
    simp only
    have hh := cb.heap
    simp only [hc, ite_true] at hh
    refine hh.2 r hr fun hm => ?_
    simp only [machRoots, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter] at hm
    rcases hm with ((⟨x, hx, e⟩ | ⟨⟨fr, j⟩, hz, x, hx, e⟩) | ⟨f, -, e⟩) | ⟨i, -, e⟩
    · cases x with
      | slot off => simp [FLoc.at] at e
      | reg r' =>
        simp only [FLoc.at, Loc.reg.injEq] at e
        subst e
        exact ownCsr r' hx hs
    · have hj := List.mem_zipIdx_iff_getElem?.mp hz
      cases j with
      | zero =>
        rw [hfr] at hj
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        rcases frameLoc_zero (prog := prog) (t := t) hsp x with h | ⟨r', b, -, hb, -, -⟩
        · rw [h] at e
          apply hnr
          simp only [machRoots, List.mem_append, List.mem_map, List.mem_flatMap]
          exact .inl (.inl (.inl ⟨x, hx, e⟩))
        · rw [hb] at e; simp at e
      | succ j =>
        rw [hfr] at hj
        simp only [List.getElem?_cons_succ] at hj
        rcases frameLoc_succ (prog := prog) hfr sen hsp j (fr.sp + BitVec.ofNat 64 arch.raPush) x with
          h | ⟨r', b, -, hb, -, -, -⟩
        · rw [h] at e
          apply hnr
          simp only [machRoots, List.mem_append, List.mem_map, List.mem_flatMap]
          exact .inl (.inl (.inr ⟨(fr, j), List.mem_zipIdx_iff_getElem?.mpr hj, x, hx, e⟩))
        · rw [hb] at e; simp at e
    · simp at e
    · simp at e


/-- **What a return edge does** (`Ret`, or a tail jump to `beamc_xret`): pops the top frame,
resumes at its return op, keeps memory, the process and the stack bounds, raises SP by the return
address, and keeps every register outside `havoc`, SP and the return register. (A restart row also
lowers the frames, to `[]` at op `0`: `npc` excludes it.) -/
theorem ret_facts {t : State W} {tr : Trace} {t' : State W} {fr : MachFrame} {rest : List MachFrame}
    (e : MachEvStep arch abi prog tbl runtime t tr t') (hfr : t.frames = fr :: rest)
    (hf : t'.frames = rest) (npc : t'.m.pc ≠ 0) (rs : arch.spReg ≠ arch.retReg) :
    t'.func = fr.func ∧ t'.m.pc = fr.retOp ∧ t'.entered = true ∧ t'.outcome = .running ∧
    t'.m.mem = t.m.mem ∧ t'.proc = t.proc ∧ t'.stackLo = t.stackLo ∧
    t'.m.regs arch.spReg = fr.sp + BitVec.ofNat 64 arch.raPush ∧
    (∀ r, r ∉ arch.havoc → r ≠ arch.spReg → r ≠ arch.retReg → t'.m.regs r = t.m.regs r) := by
  cases e with
  | ret hrun _ hfr' hsp _ post =>
    rw [hfr] at hfr'; simp only [List.cons.injEq] at hfr'; obtain ⟨rfl, rfl⟩ := hfr'
    exact ⟨rfl, post.2.2.2.1, rfl, hrun, post.2.2.1, rfl, rfl, by rw [post.1, hsp],
      fun r h1 h2 _ => post.2.1 r h1 h2⟩
  | xret hrun _ _ hfr' hsp _ post =>
    rw [hfr] at hfr'; simp only [List.cons.injEq] at hfr'; obtain ⟨rfl, rfl⟩ := hfr'
    refine ⟨rfl, post.2.2.2.1, rfl, hrun, by rw [post.2.2.1]; rfl, rfl, rfl,
      by rw [post.1]; simp [MState.set, Function.update_of_ne rs, hsp], ?_⟩
    intro r h1 h2 h3
    rw [post.2.1 r h1 h2]
    simp [MState.set, Function.update_of_ne h3]
  | rtCall _ hc _ h =>
    exfalso
    unfold RowSat at h
    obtain ⟨hres, -⟩ := h
    split at hres
    · have h3 := hres.2.2.1
      rw [hf, hfr] at h3
      have := congrArg List.length h3
      simp at this
    · have h3 := hres.2.2.1
      rw [hf, hfr] at h3
      have := congrArg List.length h3
      simp at this
    · exact npc hres.1
  | _ =>
    exfalso
    have l1 := congrArg List.length hf
    have l2 := congrArg List.length hfr
    simp only [List.length_cons] at l1 l2
    omega

/-- **The frame geometry at the return edge** (proved on both architectures: `CalleeFrame.exit_geo`; from the
architecture's register roles and `FrameCert.regs`): the registers the caller's roots, its CSRs, `ctx` and the
heap top live in survive a return edge. (The callee's frame is down there: `FrameExit` restored its
saved CSRs, so what it kept is read in the registers.) That the caller called from inside its frame
is the caller's `Pre`. -/
structure ExitGeo (arch : MachEv.Arch) (prog : MachEv.Prog) (s t : State W) : Prop where
  kept : ∀ r, (r ∈ arch.csrs ∨ r = arch.ctxReg ∨ r = arch.heapReg ∨
      ∃ i, FLoc.reg r ∈ rowAt prog s i) →
    r ∉ arch.havoc ∧ r ≠ arch.spReg ∧ r ≠ arch.retReg

/-- **The return edge out of the callee's own frame gives the `CallBack`** of a collecting row that
writes every `ctx` word, with no written slots and no live x registers, and the stack bound (proved
from what the callee kept so far, the return edge and the exit geometry). -/
theorem exit_callBack {row : AbiRow} {s t t' : State W}
    {tr : Trace} (hc : row.collects = true) (aw : row.ctxWrites = fun _ => true)
    (lx0 : ∀ m, row.liveX m = 0)
    (hfr : t.frames = ⟨s.func, s.m.pc + 1, s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush⟩ ::
      s.frames) (sen : FrameUp arch prog s)
    {u : State W} (hum : u.m = t.m) (hup : u.proc = t.proc) (huf : u.frames = t.frames)
    (hue : u.entered = false) (hus : u.stackLo = t.stackLo) (sf : SoFar arch abi prog s u)
    (e : MachEvStep arch abi prog tbl runtime t tr t') (hf : t'.frames = s.frames)
    (npc : t'.m.pc ≠ 0) (rs : arch.spReg ≠ arch.retReg) (g : ExitGeo arch prog s t) :
    CallBack arch abi prog row s t' ∧ StackLim abi s t' := by
  obtain ⟨hfn, hpc, hen, hrun, hmem, hproc, hlo, hsp, hregs⟩ := ret_facts e hfr hf npc rs
  have hvu : heapView arch prog u = heapView arch prog t := by unfold heapView; rw [hum, hup]
  have hcu : ∀ f, ctxWord abi u f = ctxWord abi t f := by intro f; simp [ctxWord, hum, hup]
  have hru : ∀ l, u.read l = t.read l := by intro l; cases l <;> simp [State.read, hum]
  have rk : ∀ r, (r ∈ arch.csrs ∨ r = arch.ctxReg ∨ r = arch.heapReg ∨
      ∃ i, FLoc.reg r ∈ rowAt prog s i) → t'.m.regs r = t.m.regs r := fun r h =>
    let ⟨a, b, c⟩ := g.kept r h; hregs r a b c
  have hv : heapView arch prog t' = heapView arch prog t := by
    unfold heapView; rw [hmem, hproc, rk arch.heapReg (.inr (.inr (.inl rfl)))]
  have hcw : ∀ f, ctxWord abi t' f = ctxWord abi t f := by intro f; simp [ctxWord, hmem, hproc]
  have hsp' : s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush + BitVec.ofNat 64 arch.raPush =
      s.m.regs arch.spReg := BitVec.sub_add_cancel _ _
  -- every caller-level root reads the same in `t` (seen from the callee) and in `t'` (back)
  have rd : ∀ i x, x ∈ rowAt prog s i → i ≤ s.frames.length →
      t'.read (lvlLoc arch prog s 0 i x) = u.read (lvlLoc arch prog u 1 i x) := by
    intro i x hx hi
    have regKeep : ∀ r, x = .reg r → t'.m.regs r = t.m.regs r := fun r h =>
      rk r (.inr (.inr (.inr ⟨i, h ▸ hx⟩)))
    cases i with
    | zero =>
      have hl : lvlLoc arch prog u 1 0 x = frameLoc arch prog u 0
          (s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush + BitVec.ofNat 64 arch.raPush) x := by
        simp [lvlLoc, huf, hfr]
      have hs : lvlLoc arch prog s 0 0 x = FLoc.at (s.m.regs arch.spReg) x := by simp [lvlLoc]
      rw [hl, hs, hru]
      rcases frameLoc_zero (prog := prog) (t := u) hsp' x with h | ⟨r, b, rfl, hb, hen', -⟩
      · rw [h]
        cases x with
        | slot off => simp [FLoc.at, State.read, hmem]
        | reg r => simp [FLoc.at, State.read, regKeep r rfl]
      · rw [hue] at hen'; cases hen'
    | succ j =>
      have hlt : j < s.frames.length := by omega
      obtain ⟨fr, hj⟩ : ∃ fr, s.frames[j]? = some fr := ⟨_, List.getElem?_eq_getElem hlt⟩
      have hl : lvlLoc arch prog u 1 (j + 1) x = frameLoc arch prog u (j + 1)
          (fr.sp + BitVec.ofNat 64 arch.raPush) x := by
        simp [lvlLoc, huf, hfr, hj]
      have hs : lvlLoc arch prog s 0 (j + 1) x = frameLoc arch prog s j
          (fr.sp + BitVec.ofNat 64 arch.raPush) x := by
        simp [lvlLoc, hj]
      rw [hl, hs, hru]
      rcases frameLoc_succ (prog := prog) (t := u) (huf.trans hfr) sen hsp' j
        (fr.sp + BitVec.ofNat 64 arch.raPush) x with h | ⟨r, b, rfl, hb, hen', -, -⟩
      · rw [h]
        cases x with
        | slot off => simp [frameLoc, State.read, hmem]
        | reg r =>
          cases hq : frameLoc arch prog s j (fr.sp + BitVec.ofNat 64 arch.raPush) (.reg r) with
          | slot a => simp [State.read, hmem]
          | reg r' =>
            have : r' = r := by
              simp only [frameLoc] at hq
              split at hq <;> simp_all
            subst this
            simp [State.read, regKeep r' rfl]
      · rw [hue] at hen'; cases hen'
  have slim : StackLim abi s t' := fun h => by
    obtain ⟨e1, l1, u1⟩ := sf.slim h
    refine ⟨by rw [hlo, ← hus]; exact e1, ?_, ?_⟩
    · rw [hcw, ← hcu]; exact l1
    · rw [hcw, ← hcu]; exact u1
  refine ⟨⟨by simpa using hpc, by simpa using hfn, hf, hrun, by simpa [hsp'] using hsp,
    (rk _ (.inr (.inl rfl))).trans (by rw [← hum]; exact sf.ctx),
    by rw [hproc, ← hup]; exact sf.ctxAddr, fun _ => hen,
    fun f _ hw => by simp [aw] at hw, fun a ha h8 => ?_, ?_, fun _ => ?_⟩, slim⟩
  rotate_left 2
  · rw [lx0, aw]
    obtain ⟨g', g3, gw⟩ := sf.move
    refine ⟨g', g3, fun l hl hval => ?_⟩
    simp only [machRoots, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter] at hl
    rcases hl with ((⟨x, hx, rfl⟩ | ⟨⟨fr, j⟩, hz, x, hx, rfl⟩) | ⟨f, ⟨-, hw⟩, rfl⟩) | ⟨i, ⟨hi, -⟩, rfl⟩
    · have hx0 : x ∈ rowAt prog s 0 := by simpa [rowAt] using hx
      have h0 : lvlLoc arch prog s 0 0 x = FLoc.at (s.m.regs arch.spReg) x := by simp [lvlLoc]
      rw [← h0] at hval ⊢
      exact (rd 0 x hx0 (Nat.zero_le _)).trans (gw 0 x (Nat.zero_le _) hx0 hval)
    · have hj := List.mem_zipIdx_iff_getElem?.mp hz
      have hlt : j < s.frames.length := (List.getElem?_eq_some_iff.mp hj).1
      have hx1 : x ∈ rowAt prog s (j + 1) := by simpa [rowAt, hj] using hx
      have h1 : lvlLoc arch prog s 0 (j + 1) x =
          frameLoc arch prog s j (fr.sp + BitVec.ofNat 64 arch.raPush) x := by simp [lvlLoc, hj]
      rw [← h1] at hval ⊢
      exact (rd (j + 1) x hx1 hlt).trans (gw (j + 1) x hlt hx1 hval)
    · simp at hw
    · simp at hi
  · rw [hmem, ← hum]
    rcases sf.stack a ha h8 with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨hc, by rw [lx0, aw]; exact h⟩)
  · simp only [hc, ite_true]
    rw [lx0, aw]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro l hl v hval
      show FullRepr (heapView arch prog t') (t'.read l) v
      rw [hv]
      simp only [machRoots, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter] at hl
      rcases hl with ((⟨x, hx, rfl⟩ | ⟨⟨fr, j⟩, hz, x, hx, rfl⟩) | ⟨f, ⟨-, hw⟩, rfl⟩) | ⟨i, ⟨hi, -⟩, rfl⟩
      · have hx0 : x ∈ rowAt prog s 0 := by simpa [rowAt] using hx
        have h0 : lvlLoc arch prog s 0 0 x = FLoc.at (s.m.regs arch.spReg) x := by simp [lvlLoc]
        rw [← h0, rd 0 x hx0 (Nat.zero_le _), ← hvu]
        exact sf.roots 0 x v (Nat.zero_le _) hx0 (by rw [h0]; exact hval)
      · have hj := List.mem_zipIdx_iff_getElem?.mp hz
        have hlt : j < s.frames.length := (List.getElem?_eq_some_iff.mp hj).1
        have hx1 : x ∈ rowAt prog s (j + 1) := by simpa [rowAt, hj] using hx
        have h1 : lvlLoc arch prog s 0 (j + 1) x =
            frameLoc arch prog s j (fr.sp + BitVec.ofNat 64 arch.raPush) x := by simp [lvlLoc, hj]
        rw [← h1, rd (j + 1) x hx1 hlt, ← hvu]
        exact sf.roots (j + 1) x v hlt hx1 (by rw [h1]; exact hval)
      · simp at hw
      · simp at hi
    · rw [hv, hproc, ← hvu, ← hup]; exact sf.procs.1
    · rw [hv, hproc, ← hvu, ← hup]; exact sf.procs.2.1
    · rw [hv, hproc, ← hvu, ← hup]; exact sf.procs.2.2.1
    · rw [hv, hproc, ← hvu, ← hup]; exact sf.procs.2.2.2
    · intro k hk; simp at hk
    · intro r hr hnr
      rw [rk r (.inl hr), ← sf.csr r hr hnr]
      simp [homeCsr, frameLoc, youngerFrames, hue, State.read, hum]

/-- **The frame geometry at an inner call site** `t` of the callee called at `s` (proved on both
architectures: `CalleeFrame.callGeo_of`; from `FrameCert`, the activation chain and the callee's
position `AtCall`, which its walk gives): the callee called from inside its frame, or has none (`FrameUp`); the caller's live stack is in the callee's;
the callee's own roots and its save slots lie outside the caller's stack; the callee keeps a CSR
root only once it saved it; its save slots lie in its live stack; the save slot of a CSR that is no
root of the caller is no root at the inner call. -/
structure CallGeo (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (row : AbiRow)
    (s t : State W) : Prop where
  ten : FrameUp arch prog t
  inT : ∀ a, InStack arch s a → InStack arch t a
  own : ∀ x ∈ (prog.stackRoots t.func (t.m.pc + 1)).getD [], ∀ a, InStack arch s a →
    FLoc.at (t.m.regs arch.spReg) x ≠ .slot (BitVec.ofNat 64 a)
  save : ∀ r b, t.entered = true → saveSlot arch prog t.func (t.m.regs arch.spReg) r = some b →
    ∀ a, InStack arch s a → b ≠ BitVec.ofNat 64 a
  ownCsr : ∀ r, FLoc.reg r ∈ (prog.stackRoots t.func (t.m.pc + 1)).getD [] →
    saveSlot arch prog t.func (t.m.regs arch.spReg) r ≠ none
  saveIn : ∀ r b, saveSlot arch prog t.func (t.m.regs arch.spReg) r = some b →
    InStack arch t b.toNat ∧ b.toNat % 8 = 0
  saveNotRoot : ∀ r b, saveSlot arch prog t.func (t.m.regs arch.spReg) r = some b →
    Loc.reg r ∉ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true) →
    Loc.slot b ∉ machRoots arch abi prog t (t.m.pc + 1) (row.liveX t.m) row.ctxWrites

end BeamcProofs.RouteB.Checker.Callee

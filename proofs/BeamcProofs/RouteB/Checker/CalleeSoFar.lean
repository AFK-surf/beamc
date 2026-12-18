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

end BeamcProofs.RouteB.Checker.CalleeSoFar

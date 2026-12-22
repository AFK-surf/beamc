import BeamcProofs.RouteB.Checker.CalleeFrame
import BeamcProofs.RouteB.Checker.CalleeRun

/-!
# `Kept` across a return (`CUT-P-CALLEE`'s `exit` and `call`; P1)

The two premises of `CalleeRun.stackK_pop` that are the frames' alone:

* `kept_exit`: the return edge out of a frame that has kept its caller gives the call's `CallBack`
  and stack bound (`exit_geo`, `exit_callBack`), once the caller's CSRs are back (`csrBack`, from the walk's exit);
* `kept_call`: a `CallBack` of the call at `t` keeps what `t` had kept of its own caller `s`
  (`callGeo_of`, `soFar_callBack`), given where `t` is at that call (`AtCall`, from the walk:
  `atCall_of_offset`), the activation chain at `s` (`ChainUp`) and the machine separated at `t`.

`ChainUp` is carried from call to call by `chain_callee`. The callee's outcome (returned or raised)
is not here: it is the walk's at its end (`CUT-P-ENDS`).
-/

namespace BeamcProofs.RouteB.Checker.CalleeRun

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.Callee

variable {World : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {tbl : MachEv.AbiTable World} {runtime : Runtime World} {row : MachEv.AbiRow}

/-- **The summary row of a compiled callee**: it collects, may write every `ctx` word, writes no slot
of its caller and reads no x register live. -/
structure CalleeRow (row : MachEv.AbiRow) : Prop where
  collects : row.collects = true
  ctxWrites : row.ctxWrites = fun _ => true
  noSlots : ∀ m, row.writtenSlots m = []
  noX : ∀ m, row.liveX m = 0

/-- **`exit`**: the return edge gives the call's `CallBack` and the stack bound. `csrBack`: at the exit
the callee holds the caller's CSRs again (the walk's, `exit_ok`: every CSR is its entry word). -/
theorem kept_exit (hr : CalleeRow row) (c : FrameCert arch prog) (k : RetKeeps arch)
    (rs : arch.spReg ≠ arch.retReg) {s t t' : MachEv.State World} {tr : Trace}
    (sup : FrameUp arch prog s) (h : Kept arch abi prog s t)
    (csrBack : ∀ r ∈ arch.csrs,
      Loc.reg r ∉ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true) → t.m.regs r = s.m.regs r)
    (e : MachEvStep arch abi prog tbl runtime t tr t') (hf : t'.frames = s.frames)
    (hpc : t'.m.pc = s.m.pc + 1) :
    CallBack arch abi prog row s t' ∧ StackLim abi s t' := by
  obtain ⟨down, g⟩ := exit_geo c k e h.frames hf hpc
  have sfd : KeptSoFar arch abi prog s (frameView (spUp arch s t) t) := h.soFar
  rw [down] at sfd
  have sf : SoFar arch abi prog s { t with entered := false } :=
    KeptSoFar.withCsr (by simpa [frameView] using sfd) fun r hrc hn => by
      rw [← csrBack r hrc hn]
      simp [homeCsr, frameLoc, youngerFrames, State.read]
  exact exit_callBack hr.collects hr.ctxWrites hr.noX h.frames sup (u := { t with entered := false })
    rfl rfl rfl rfl rfl sf e hf (by omega) rs g

/-- **`call`**: a collecting row's `CallBack` at `t` (a compiled callee's summary, or a runtime row's:
`rowSat_callBack`) keeps what `t` had kept of its own caller `s`. The `ctx` words the row leaves are
apart from the stack (`Separated`). -/
theorem kept_call (hc : row.collects = true) (noW : ∀ m, row.writtenSlots m = [])
    (lay : SaveLayout arch) (c : FrameCert arch prog)
    {s t t' : MachEv.State World} (chain : ChainUp arch prog s) (sup : FrameUp arch prog s)
    (h : Kept arch abi prog s t) (at_ : AtCall arch prog s t) (sep : Separated arch abi t)
    (lo : t.stackLo.toNat ≤ (t.m.regs arch.spReg).toNat)
    (cb : CallBack arch abi prog row t t') (sl : StackLim abi t t') : Kept arch abi prog s t' := by
  have g : CallGeo arch abi prog row s t := callGeo_of lay c chain sup h.frames at_ sep lo
  have up := spUp_call c at_
  have sft : KeptSoFar arch abi prog s t := (keptSoFar_frameView up).mp h.soFar
  have hsp : s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush + BitVec.ofNat 64 arch.raPush =
      s.m.regs arch.spReg := BitVec.sub_add_cancel _ _
  refine ⟨cb.frames.trans h.frames, ?_⟩
  show KeptSoFar arch abi prog s (frameView (spUp arch s t') t')
  rw [spUp_congr cb.sp]
  exact (keptSoFar_frameView (up.imp_right fun x => by rw [cb.func]; exact x)).mpr
    (keptSoFar_callBack hc h.frames g.ten sft cb sl
      (stack_callBack (fun f hf _ => ctxApart_of_sep sep lo f hf) noW h.frames sup hsp g.inT g.own
        g.save sft cb))

/-- **`call` for a row that does not collect** (a runtime call): the stack and every representation
are kept, so the caller's roots, all slots (`FrameCert.noRegs`), read the same. Its `CallBack` does
not speak of the process parts (`procs`: from `RowSat`) and only of aligned words (`slot8`: a
StackMap slot is 8-aligned). -/
theorem kept_call_nc (hc : row.collects = false) (noW : ∀ m, row.writtenSlots m = [])
    (lay : SaveLayout arch) (c : FrameCert arch prog)
    (slot8 : ∀ g p rs, prog.stackRoots g p = some rs → ∀ off, FLoc.slot off ∈ rs → off % 8 = 0)
    {s t t' : MachEv.State World} (chain : ChainUp arch prog s)
    (h : Kept arch abi prog s t) (at_ : AtCall arch prog s t)
    (cb : CallBack arch abi prog row t t') (sl : StackLim abi t t')
    (procs : WordsKeep (heapView arch prog t) (heapView arch prog t') t.proc.mailbox t'.proc.mailbox ∧
      WordsKeep (heapView arch prog t) (heapView arch prog t') (t.proc.dict.map Prod.fst) (t'.proc.dict.map Prod.fst) ∧
      WordsKeep (heapView arch prog t) (heapView arch prog t') (t.proc.dict.map Prod.snd) (t'.proc.dict.map Prod.snd) ∧
      WordsKeep (heapView arch prog t) (heapView arch prog t') t.proc.peers t'.proc.peers) :
    Kept arch abi prog s t' := by
  have up := spUp_call c at_
  have sft : KeptSoFar arch abi prog s t := (keptSoFar_frameView up).mp h.soFar
  have hsz := (s.m.regs arch.spReg).isLt
  have htz := s.stackTop.isLt
  have asp := at_.sp
  have ra8 := lay.ra8
  have hh := cb.heap
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hh
  obtain ⟨-, -, repr, -⟩ := hh
  have same := lvlLoc_congr (arch := arch) (prog := prog) cb.frames cb.func cb.sp
    (at_.up.imp_left fun x => (cb.entered x).trans x.symm)
  -- an aligned word of the caller's live stack is kept
  have word : ∀ a, InStack arch s a → a % 8 = 0 →
      t'.m.mem.read64 (BitVec.ofNat 64 a) = t.m.mem.read64 (BitVec.ofNat 64 a) := by
    intro a ha h8
    rcases cb.stack a ⟨by have := ha.1; omega, by rw [at_.top]; exact ha.2⟩ h8 with
      ⟨base, len, hw, -⟩ | e | ⟨hc', -⟩
    · simp [noW] at hw
    · exact e
    · rw [hc] at hc'; cases hc'
  refine ⟨cb.frames.trans h.frames, ?_⟩
  show KeptSoFar arch abi prog s (frameView (spUp arch s t') t')
  rw [spUp_congr cb.sp]
  refine (keptSoFar_frameView (up.imp_right fun x => by rw [cb.func]; exact x)).mpr
    ⟨cb.ctx.trans sft.ctx, cb.ctxAddr.trans sft.ctxAddr, fun a ha h8 => ?_, fun i x v hi hx hv => ?_,
      ⟨wordsKeep_trans sft.procs.1 procs.1, wordsKeep_trans sft.procs.2.1 procs.2.1,
        wordsKeep_trans sft.procs.2.2.1 procs.2.2.1, wordsKeep_trans sft.procs.2.2.2 procs.2.2.2⟩,
      stackLim_trans sft.slim sl⟩
  · rw [word a ha h8]; exact sft.stack a ha h8
  · have h1 := repr _ v (sft.roots i x v hi hx hv)
    rw [same]
    cases x with
    | reg r => exact (noRegRoot_of c s i r hx).elim
    | slot off =>
      -- the root's address: the caller level's body SP plus the offset, in the caller's live stack
      obtain ⟨b, hb, hin, hb8⟩ : ∃ b, lvlLoc arch prog t 1 i (.slot off) = .slot b ∧
          InStack arch s b.toNat ∧ b.toNat % 8 = 0 := by
        cases i with
        | zero =>
          have hin := curRoots_of c chain off hx
          refine ⟨s.m.regs arch.spReg + BitVec.ofNat 64 off, ?_, ?_, ?_⟩
          · simp [lvlLoc, frameLoc, h.frames, frameOf, BitVec.sub_add_cancel]
          · unfold InStack; rw [toNat_add_ofNat (by omega)]; omega
          · have o8 : off % 8 = 0 := by
              cases hrs : prog.stackRoots s.func (s.m.pc + 1) with
              | none => simp [rowAt, hrs] at hx
              | some rs => exact slot8 _ _ rs hrs off (by simpa [rowAt, hrs] using hx)
            have := chain.1
            rw [toNat_add_ofNat (by omega)]; omega
        | succ j =>
          obtain ⟨fr, hj⟩ : ∃ fr, s.frames[j]? = some fr :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          have hx' : FLoc.slot off ∈ (prog.stackRoots fr.func fr.retOp).getD [] := by
            simpa [rowAt, hj] using hx
          have hin : InStack arch s
              (fr.sp + BitVec.ofNat 64 arch.raPush + BitVec.ofNat 64 off).toNat :=
            callerRoots_of lay c chain (fr, j) (List.mem_zipIdx_iff_getElem?.mpr hj)
            (.slot off) hx' _ rfl
          obtain ⟨m1, m2⟩ := chain_mem chain.2 fr (List.mem_of_getElem? hj)
          have f8 := chain_mem8 lay c (by have := chain.1; have := c.frame8 s.func; omega) chain.2 fr
            (List.mem_of_getElem? hj)
          cases hrs : prog.stackRoots fr.func fr.retOp with
          | none => rw [hrs] at hx'; simp at hx'
          | some rs =>
            have hm : FLoc.slot off ∈ rs := by rw [hrs] at hx'; simpa using hx'
            have o8 := slot8 _ _ rs hrs off hm
            have sz := c.slots _ _ rs hrs _ hm off rfl
            refine ⟨fr.sp + BitVec.ofNat 64 arch.raPush + BitVec.ofNat 64 off, ?_, hin, ?_⟩
            · simp [lvlLoc, frameLoc, h.frames, hj]
            · rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega),
                toNat_add_ofNat (by omega)]
              omega
      have w := word b.toNat hin hb8
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at w
      rw [hb] at h1 ⊢
      simpa [State.read, w] using h1

/-! ## What the call edge asks of the caller's roots (`CalleeEntry.kept_callFunc`; LV) -/

/-- **`slotsIn`**: every slot root of the caller's levels lies in its live stack. -/
theorem slotsIn_of (lay : SaveLayout arch) (c : FrameCert arch prog) {s : MachEv.State World}
    (g : ChainUp arch prog s) : ∀ i x b, i ≤ s.frames.length → x ∈ rowAt prog s i →
      lvlLoc arch prog s 0 i x = .slot b → InStack arch s b.toNat := by
  intro i x b hi hx hl
  cases i with
  | zero =>
    cases x with
    | reg r => simp [lvlLoc, FLoc.at] at hl
    | slot off =>
      have hb : s.m.regs arch.spReg + BitVec.ofNat 64 off = b := by
        simpa [lvlLoc, FLoc.at] using hl
      subst hb
      have h := curRoots_of c g off hx
      have ht := s.stackTop.isLt
      unfold InStack
      rw [toNat_add_ofNat (by omega)]
      omega
  | succ j =>
    obtain ⟨fr, hj⟩ : ∃ fr, s.frames[j]? = some fr := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact callerRoots_of lay c g (fr, j) (List.mem_zipIdx_iff_getElem?.mpr hj) x
      (by simpa [rowAt, hj] using hx) b (by simpa [lvlLoc, hj] using hl)

/-- The registers the caller keeps things in survive a call edge. -/
def CallKeeps (arch : MachEv.Arch) : Prop :=
  ∀ r, (r ∈ arch.csrs ∨ r = arch.ctxReg ∨ r = arch.heapReg) →
    r ∉ arch.havoc ∧ r ≠ arch.spReg ∧ arch.raReg ≠ some r

theorem callKeeps_x86 : CallKeeps MachEv.Arch.x86 := by
  intro r h
  simp only [MachEv.Arch.x86, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
    true_and, ne_eq, reduceCtorEq, and_true] at h ⊢
  omega

theorem callKeeps_a64 : CallKeeps MachEv.Arch.a64 := by
  intro r h
  simp only [MachEv.Arch.a64, List.mem_cons, List.not_mem_nil, or_false, ne_eq,
    Option.some.injEq] at h ⊢
  omega

/-- **`regsOk`**: the registers the caller needs back are none the call changes. -/
theorem regsOk_of (c : FrameCert arch prog) (k : CallKeeps arch) (s : MachEv.State World) :
    ∀ r, (r ∈ arch.csrs ∨ r = arch.ctxReg ∨ r = arch.heapReg ∨ ∃ i, FLoc.reg r ∈ rowAt prog s i) →
      r ∉ arch.havoc ∧ r ≠ arch.spReg ∧ arch.raReg ≠ some r := by
  intro r h
  have row : ∀ g p, FLoc.reg r ∈ (prog.stackRoots g p).getD [] → r ∈ arch.csrs := by
    intro g p hr
    cases hrs : prog.stackRoots g p with
    | none => rw [hrs] at hr; simp at hr
    | some rs =>
      rw [hrs] at hr
      exact (BeamcProofs.Sim.F0.savedCsrs_sublist _ _).subset
        (c.regs _ _ rs hrs r (by simpa using hr))
  rcases h with h | h | h | ⟨i, h⟩
  · exact k r (.inl h)
  · exact k r (.inr (.inl h))
  · exact k r (.inr (.inr h))
  · refine k r (.inl ?_)
    cases i with
    | zero => exact row _ _ h
    | succ j =>
      cases hj : s.frames[j]? with
      | none => simp [rowAt, hj] at h
      | some fr => exact row fr.func fr.retOp (by simpa [rowAt, hj] using h)

/-! ## What a pending call's state carries -/

/-- **A state at a call site, as the frames see it** (`KeptChain`'s `Site`): the activation chain below
it, its frame up (or none), the machine separated, SP above `stackLo`. -/
structure SiteOk (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (s : MachEv.State World) : Prop where
  chain : ChainUp arch prog s
  up : FrameUp arch prog s
  sep : Separated arch abi s
  lo : s.stackLo.toNat ≤ (s.m.regs arch.spReg).toNat

/-- `kept_call` from the two layers' `SiteOk` and the position between them. -/
theorem kept_call_site (hc : row.collects = true) (noW : ∀ m, row.writtenSlots m = [])
    (lay : SaveLayout arch) (c : FrameCert arch prog)
    {s t t' : MachEv.State World} (hs : SiteOk arch abi prog s) (h : Kept arch abi prog s t)
    (at_ : AtCall arch prog s t) (ht : SiteOk arch abi prog t)
    (cb : CallBack arch abi prog row t t') (sl : StackLim abi t t') : Kept arch abi prog s t' :=
  kept_call hc noW lay c hs.chain hs.up h at_ ht.sep ht.lo cb sl

/-- **Inward**: a callee's own call site, from its caller's and the position between them. -/
theorem site_callee (lay : SaveLayout arch) (c : FrameCert arch prog) {s t t₁ : MachEv.State World}
    (hs : SiteOk arch abi prog s) (h : Kept arch abi prog s t) (at_ : AtCall arch prog s t)
    (sep : Separated arch abi t) (site : CallSite prog tbl t)
    (e : MachEvStep arch abi prog tbl runtime t [] t₁) : SiteOk arch abi prog t :=
  ⟨chain_callee lay c hs.chain h.frames at_, at_.up, sep, by have := callSite_lo site e; omega⟩

/-- **Outermost**: the entry function at a call site, its body SP one frame below the SP `s₀` was
entered at (`EntryInit`: room for the boot return address below `stackTop`, 16-aligned above it). -/
theorem site_top (lay : SaveLayout arch) (c : FrameCert arch prog) {f : Nat}
    {s₀ t t₁ : MachEv.State World} (init : EntryInit arch abi prog f s₀) (top : t.frames = [])
    (up : FrameUp arch prog t)
    (sp : (t.m.regs arch.spReg).toNat + prog.frameSize t.func = (s₀.m.regs arch.spReg).toNat)
    (st : t.stackTop = s₀.stackTop) (sep : Separated arch abi t) (site : CallSite prog tbl t)
    (e : MachEvStep arch abi prog tbl runtime t [] t₁) : SiteOk arch abi prog t := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hi, al, -⟩ := init
  refine ⟨⟨?_, ?_⟩, up, sep, by have := callSite_lo site e; omega⟩
  · have h8 := c.frame8 t.func
    have ra8 := lay.ra8
    omega
  · rw [top, sp, st]
    exact hi

/-- `kept_exit` from the caller's `SiteOk`. -/
theorem kept_exit_site (hr : CalleeRow row) (c : FrameCert arch prog) (k : RetKeeps arch)
    (rs : arch.spReg ≠ arch.retReg) {s t t' : MachEv.State World} {tr : Trace}
    (hs : SiteOk arch abi prog s) (h : Kept arch abi prog s t)
    (csrBack : ∀ r ∈ arch.csrs,
      Loc.reg r ∉ machRoots arch abi prog s (s.m.pc + 1) 0 (fun _ => true) → t.m.regs r = s.m.regs r)
    (e : MachEvStep arch abi prog tbl runtime t tr t') (hf : t'.frames = s.frames)
    (hpc : t'.m.pc = s.m.pc + 1) :
    CallBack arch abi prog row s t' ∧ StackLim abi s t' :=
  kept_exit hr c k rs hs.up h csrBack e hf hpc

open BeamcProofs.RouteB.Checker.CutWhole in
/-- **A return edge pops the stack relation** (`stackK_pop` with its `exit` and `call` proved): what is
left of a return is the source's step and the outcome. -/
theorem stackK_return {P : WProg World} {mabi : MachEv.Abi} (hr : CalleeRow row)
    (lay : SaveLayout P.arch) (c : FrameCert P.arch P.prog) (rk : RetKeeps P.arch)
    (rs : P.arch.spReg ≠ P.arch.retReg) {k : Kont World} {ks : List (Kont World)}
    {σs σs' : BeamcProofs.Spec.FullMachine.State World} {σt σt' : MachEv.State World} {tr : Trace}
    (h : StackK P mabi row (SiteOk P.arch mabi P.prog) (AtCall P.arch P.prog) (k :: ks) σs σt)
    (hs : σs.stack = k.cont :: σs'.stack)
    (csrBack : ∀ r ∈ P.arch.csrs,
      Loc.reg r ∉ machRoots P.arch mabi P.prog k.call (k.call.m.pc + 1) 0 (fun _ => true) →
        σt.m.regs r = k.call.m.regs r)
    (e : MachEvStep P.arch mabi P.prog tbl runtime σt tr σt') (hf : σt'.frames = k.call.frames)
    (hpc : σt'.m.pc = k.call.m.pc + 1) :
    TgtBack P mabi row k σt' ∧ ResumeOk P mabi row k ∧
      StackK P mabi row (SiteOk P.arch mabi P.prog) (AtCall P.arch P.prog) ks σs' σt' :=
  stackK_pop h hs (fun kp st => kept_exit_site hr c rk rs st kp csrBack e hf hpc)
    (fun _ kp ss at_ st cb sl => kept_call_site hr.collects hr.noSlots lay c ss kp at_ st cb sl)

end BeamcProofs.RouteB.Checker.CalleeRun

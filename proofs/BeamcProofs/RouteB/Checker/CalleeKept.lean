import BeamcProofs.RouteB.Checker.CalleeFrame
import BeamcProofs.RouteB.Checker.CalleeRun
import BeamcProofs.Sim.OffKeep

/-!
# `Kept` across a return (`CUT-P-CALLEE`'s `exit` and `call`; P1)

The two premises of `CalleeRun.stackK_pop` that are the frames' alone:

* `kept_exit`: the return edge out of a frame that has kept its caller gives the call's `CallBack`
  and stack bound (`exit_geo`, `exit_callBack`), once the CSRs hold the activation's entry words again (the walk's
  exit), which are what the caller held at the call, a root's moved with its value (`CutWhole.EntryHalf`);
* `kept_call`: a `CallBack` of the call at `t` keeps what `t` had kept of its own caller `s`
  (`callGeo_of`, `stack_callBack`), given where `t` is at that call (`AtCall`, from the walk:
  `atCall_of_offset`), the activation chain at `s` (`ChainUp`) and the machine separated at `t`.

* `entry_back`: across that `CallBack` the words at the CSRs' homes are entry words of the activation again, a root's
  moved with its value. Where nothing moves the entry words stay (`EntryCsrOf.entryCsr_congr`).

`ChainUp` is carried from call to call by `chain_callee`. The callee's outcome (returned or raised)
is not here: it is the walk's at its end (`CUT-P-ENDS`).
-/

namespace BeamcProofs.RouteB.Checker.CalleeRun

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.Callee
open BeamcProofs.RouteB.Checker.CutWhole (EntryHalf)

variable {World : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {tbl : MachEv.AbiTable World} {runtime : Runtime World} {row : MachEv.AbiRow}

/-- **The summary row of a compiled callee**: it collects, may write every `ctx` word, writes no slot
of its caller and reads no x register live. -/
structure CalleeRow (row : MachEv.AbiRow) : Prop where
  collects : row.collects = true
  ctxWrites : row.ctxWrites = fun _ => true
  noSlots : ∀ m, row.writtenSlots m = []
  noX : ∀ m, row.liveX m = 0

/-- **`exit`**: the return edge gives the call's `CallBack` and the stack bound. `back`: at the exit the CSRs hold the
activation's entry words (the walk's, `exit_ok`); `ent`: what those are at the call. -/
theorem kept_exit (hr : CalleeRow row) (c : FrameCert arch prog) (k : RetKeeps arch)
    (rs : arch.spReg ≠ arch.retReg) {s t t' : MachEv.State World} {tr : Trace}
    (sup : FrameUp arch prog s) (h : Kept arch abi prog s t) {eC : Nat → BitVec 64}
    (ent : EntryHalf arch abi prog eC s t) (back : ∀ r ∈ arch.csrs, t.m.regs r = eC r)
    (e : MachEvStep arch abi prog tbl runtime t tr t') (hf : t'.frames = s.frames)
    (hpc : t'.m.pc = s.m.pc + 1) :
    CallBack arch abi prog row s t' ∧ StackLim abi s t' := by
  obtain ⟨-, g⟩ := exit_geo c k e h.frames hf hpc
  have hsp : s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush + BitVec.ofNat 64 arch.raPush =
      s.m.regs arch.spReg := BitVec.sub_add_cancel _ _
  have hreg : ∀ r, homeCsr arch prog { t with entered := false } r = t.m.regs r := fun r => by
    simp [homeCsr, frameLoc, youngerFrames, State.read]
  have sf : SoFar arch abi prog s { t with entered := false } := by
    refine ⟨h.ctx, h.ctxAddr, h.stack, fun i x v hi hx hv => ?_, h.procs, fun r hrc hn => ?_, h.slim,
      ent.move.congr fun i x hi hx => ?_⟩
    rotate_left 2
    · show State.read { t with entered := false } (lvlLoc arch prog { t with entered := false } 1 i x) =
        CutWhole.entryWord eC t (lvlLoc arch prog s 0 i x)
      cases hl : lvlLoc arch prog s 0 i x with
      | slot b =>
        rw [lvlLoc_slot (t := { t with entered := false }) h.frames sup hsp hi hl]
        rfl
      | reg r =>
        obtain rfl := lvlLoc_reg hl
        rw [lvlLoc_home (t := { t with entered := false }) h.frames sup hsp hl]
        exact (hreg r).trans (back r (regRoot_csr c hx))
    · cases hl : lvlLoc arch prog s 0 i x with
      | slot b =>
        rw [hl] at hv
        rw [lvlLoc_slot (t := { t with entered := false }) h.frames sup hsp hi hl]
        exact h.roots i x v b hi hx hl hv
      | reg r =>
        obtain rfl := lvlLoc_reg hl
        have hrc := regRoot_csr c hx
        have h1 := ent.root i r v hi hrc hx hl (by rw [hl] at hv; exact hv)
        rw [← back r hrc] at h1
        rw [lvlLoc_home (t := { t with entered := false }) h.frames sup hsp hl]
        have h2 : State.read { t with entered := false } (frameLoc arch prog { t with entered := false } 0 0 (.reg r)) =
          t.m.regs r := hreg r
        rw [h2]
        exact h1
    · rw [hreg, back r hrc]
      exact ent.keep r hrc hn
  exact exit_callBack hr.collects hr.ctxWrites hr.noX h.frames sup (u := { t with entered := false })
    rfl rfl rfl rfl rfl sf e hf (by omega) rs g

/-- **`call`**: a collecting row's `CallBack` at `t` (a compiled callee's summary, or a runtime row's:
`rowSat_callBack`) keeps what `t` had kept of its own caller `s`. The `ctx` words the row leaves are
apart from the stack (`Separated`). -/
theorem kept_call {s t t' : MachEv.State World} (hc : row.collects = true)
    (noW : ∀ a, InStack arch s a → ¬ Written row t.m a)
    (lay : SaveLayout arch) (c : FrameCert arch prog)
    (chain : ChainUp arch prog s) (sup : FrameUp arch prog s)
    (h : Kept arch abi prog s t) (at_ : AtCall arch prog s t) (sep : Separated arch abi t)
    (lo : t.stackLo.toNat ≤ (t.m.regs arch.spReg).toNat)
    (cb : CallBack arch abi prog row t t') (sl : StackLim abi t t')
    (lims : t'.stackTop = t.stackTop ∧ t'.stackLo = t.stackLo) : Kept arch abi prog s t' := by
  have g : CallGeo arch abi prog row s t := callGeo_of lay c chain sup h.frames at_ sep lo
  have hsp : s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush + BitVec.ofNat 64 arch.raPush =
      s.m.regs arch.spReg := BitVec.sub_add_cancel _ _
  have hh := cb.heap
  simp only [hc, ite_true] at hh
  obtain ⟨⟨rel, mb, d1, d2, pe, -⟩, -⟩ := hh
  refine ⟨cb.frames.trans h.frames, cb.ctx.trans h.ctx, cb.ctxAddr.trans h.ctxAddr,
    stack_callBack (fun f hf _ => ctxApart_of_sep sep lo f hf) noW h.frames sup hsp g.inT g.own g.save h.stack cb,
    fun i x v b hi hx hl hv => ?_, ⟨wordsKeep_trans h.procs.1 mb, wordsKeep_trans h.procs.2.1 d1,
      wordsKeep_trans h.procs.2.2.1 d2, wordsKeep_trans h.procs.2.2.2 pe⟩, stackLim_trans h.slim sl,
    lims.1.trans h.lims.1, lims.2.trans h.lims.2⟩
  have loc := lvlLoc_slot (t := t) h.frames sup hsp hi hl
  have h1 := rel _ (lvlLoc_mem_machRoots (abi := abi) (k := t.m.pc + 1) (liveX := row.liveX t.m)
    (written := row.ctxWrites) h.frames hi hx) v (by rw [loc]; exact h.roots i x v b hi hx hl hv)
  rw [loc] at h1
  exact h1

/-- **The entry words across a collection** in the activation called at `s`: the words at the CSRs' homes. At `t` those
are the entry words (`homes`; the checker's `csr_homes_ok` at every collection). A CSR that is no root of the caller's
levels is kept there (`csr_callBack`); one that is is a root at `t` too, and moves with its value. -/
theorem entry_back {s t t' : MachEv.State World} (hc : row.collects = true)
    (noW : ∀ r b, saveSlot arch prog t.func (t.m.regs arch.spReg) r = some b → ¬ Written row t.m b.toNat)
    (lay : SaveLayout arch) (c : FrameCert arch prog)
    (chain : ChainUp arch prog s) (sup : FrameUp arch prog s)
    (h : Kept arch abi prog s t) (at_ : AtCall arch prog s t) (sep : Separated arch abi t)
    (lo : t.stackLo.toNat ≤ (t.m.regs arch.spReg).toNat) (cb : CallBack arch abi prog row t t')
    {eC : Nat → BitVec 64} (ent : EntryHalf arch abi prog eC s t)
    (homes : ∀ r ∈ arch.csrs, homeCsr arch prog t r = eC r) :
    EntryHalf arch abi prog (homeCsr arch prog t') s t' := by
  have g : CallGeo arch abi prog row s t := callGeo_of lay c chain sup h.frames at_ sep lo
  have hsp : s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush + BitVec.ofNat 64 arch.raPush =
      s.m.regs arch.spReg := BitVec.sub_add_cancel _ _
  have hh := cb.heap
  simp only [hc, ite_true] at hh
  have rel := hh.1.1
  have same : ∀ r, frameLoc arch prog t' 0 0 (.reg r) = frameLoc arch prog t 0 0 (.reg r) := fun r =>
    lvlLoc_congr (arch := arch) (prog := prog) cb.frames cb.func cb.sp
      (g.ten.imp_left fun h => (cb.entered h).trans h.symm) 1 0 (.reg r)
  refine ⟨fun r hr hn => ?_, fun i r v hi hr hx hl hv => ?_,
    ent.move.trans (H := heapView arch prog t) (fun i x v hi hx hv => ?_) ?_⟩
  · rw [csr_callBack hc noW h.frames sup hsp g.ten g.ownCsr g.saveIn g.saveNotRoot cb r hr hn, homes r hr]
    exact ent.keep r hr hn
  · have loc := lvlLoc_home (t := t) h.frames sup hsp hl
    have h1 := ent.root i r v hi hr hx hl hv
    rw [← homes r hr] at h1
    have h2 := rel _ (lvlLoc_mem_machRoots (abi := abi) (k := t.m.pc + 1) (liveX := row.liveX t.m)
      (written := row.ctxWrites) h.frames hi hx) v (by rw [loc]; exact h1)
    rw [loc] at h2
    show FullRepr (heapView arch prog t') (t'.read (frameLoc arch prog t' 0 0 (.reg r))) v
    rw [same r]
    exact h2
  · show FullRepr (heapView arch prog t) (CutWhole.entryWord eC t (lvlLoc arch prog s 0 i x)) v
    cases hl : lvlLoc arch prog s 0 i x with
    | slot b =>
      rw [hl] at hv
      exact h.roots i x v b hi hx hl hv
    | reg r =>
      obtain rfl := lvlLoc_reg hl
      rw [hl] at hv
      exact ent.root i r v hi (regRoot_csr c hx) hx hl hv
  · obtain ⟨g', g3, gw⟩ := cb.move hc
    refine ⟨g', g3, fun i x hi hx hv => ?_⟩
    have mem := lvlLoc_mem_machRoots (arch := arch) (abi := abi) (k := t.m.pc + 1) (liveX := row.liveX t.m)
      (written := row.ctxWrites) h.frames hi hx
    replace hv : CutWhole.entryWord eC t (lvlLoc arch prog s 0 i x) &&& 3#64 = 3#64 ∨
      ∃ v, FullRepr (heapView arch prog t) (CutWhole.entryWord eC t (lvlLoc arch prog s 0 i x)) v := hv
    show CutWhole.entryWord (homeCsr arch prog t') t' (lvlLoc arch prog s 0 i x) =
      g' (CutWhole.entryWord eC t (lvlLoc arch prog s 0 i x))
    cases hl : lvlLoc arch prog s 0 i x with
    | slot b =>
      rw [hl] at hv
      rw [lvlLoc_slot (t := t) h.frames sup hsp hi hl] at mem
      exact gw _ mem hv
    | reg r =>
      obtain rfl := lvlLoc_reg hl
      rw [hl] at hv
      rw [lvlLoc_home (t := t) h.frames sup hsp hl] at mem
      have e := homes r (regRoot_csr c hx)
      have hv' : homeCsr arch prog t r &&& 3#64 = 3#64 ∨
          ∃ v, FullRepr (heapView arch prog t) (homeCsr arch prog t r) v := by rw [e]; exact hv
      show homeCsr arch prog t' r = g' (eC r)
      rw [← e]
      show t'.read (frameLoc arch prog t' 0 0 (.reg r)) = g' (t.read (frameLoc arch prog t 0 0 (.reg r)))
      rw [same r]
      exact gw _ mem hv'

/-- A byte of a word read. -/
theorem byte_of_read64 (m : Memory) (p : BitVec 64) {i : Nat} (hi : i < 8) :
    (m.read64 p).extractLsb' (8 * i) 8 = m (p + BitVec.ofNat 64 i) := by
  unfold BeamcProofs.Sim.Memory.read64
  generalize hb0 : m p = b0
  generalize hb1 : m (p + 1) = b1
  generalize hb2 : m (p + 2) = b2
  generalize hb3 : m (p + 3) = b3
  generalize hb4 : m (p + 4) = b4
  generalize hb5 : m (p + 5) = b5
  generalize hb6 : m (p + 6) = b6
  generalize hb7 : m (p + 7) = b7
  interval_cases i
  · rw [show p + BitVec.ofNat 64 0 = p by simp, hb0]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
  · rw [show BitVec.ofNat 64 1 = 1 by rfl, hb1]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
  · rw [show BitVec.ofNat 64 2 = 2 by rfl, hb2]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
  · rw [show BitVec.ofNat 64 3 = 3 by rfl, hb3]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
  · rw [show BitVec.ofNat 64 4 = 4 by rfl, hb4]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
  · rw [show BitVec.ofNat 64 5 = 5 by rfl, hb5]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
  · rw [show BitVec.ofNat 64 6 = 6 by rfl, hb6]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp
  · rw [show BitVec.ofNat 64 7 = 7 by rfl, hb7]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    interval_cases j <;> simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp

/-- Two memories with the same aligned words on `[lo, hi)`, both ends 8-aligned, have the same words
there, aligned or not. -/
theorem read64_of_aligned {m m' : Memory} {lo hi : Nat} (h64 : hi ≤ 2 ^ 64) (lo8 : lo % 8 = 0)
    (hi8 : hi % 8 = 0)
    (word : ∀ a, lo ≤ a → a + 8 ≤ hi → a % 8 = 0 →
      m'.read64 (BitVec.ofNat 64 a) = m.read64 (BitVec.ofNat 64 a))
    {b : Nat} (h1 : lo ≤ b) (h2 : b + 8 ≤ hi) :
    m'.read64 (BitVec.ofNat 64 b) = m.read64 (BitVec.ofNat 64 b) := by
  refine read64_congr fun i hi' => ?_
  have e : BitVec.ofNat 64 b + BitVec.ofNat 64 i =
      BitVec.ofNat 64 (b + i - (b + i) % 8) + BitVec.ofNat 64 ((b + i) % 8) := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 1; omega
  have hj : (b + i) % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [e, ← byte_of_read64 m' _ hj, ← byte_of_read64 m _ hj,
    word (b + i - (b + i) % 8) (by omega) (by omega) (by omega)]

/-- An aligned word of the caller's live stack across a row that does not collect. -/
theorem word_nc {s t t' : MachEv.State World} (hc : row.collects = false)
    (noW : ∀ a, InStack arch s a → ¬ Written row t.m a)
    (top : t.stackTop = s.stackTop) (below : (t.m.regs arch.spReg).toNat ≤ (s.m.regs arch.spReg).toNat)
    (cb : CallBack arch abi prog row t t') : ∀ a, InStack arch s a → a % 8 = 0 →
      t'.m.mem.read64 (BitVec.ofNat 64 a) = t.m.mem.read64 (BitVec.ofNat 64 a) := by
  intro a ha h8
  rcases cb.stack a ⟨by have := ha.1; omega, by rw [top]; exact ha.2⟩ h8 with hw | e | ⟨hc', -⟩
  · exact (noW a ha hw).elim
  · exact e
  · rw [hc] at hc'; cases hc'

/-- **The caller's slot roots across a row that does not collect** read the same. `CallBack` speaks of the stack's
aligned words only; a StackMap slot, which no check aligns, lies in a frame whose ends are aligned (`slotRoot_in`,
`read64_of_aligned`). -/
theorem sameRoots_nc {s t t' : MachEv.State World} (hc : row.collects = false)
    (noW : ∀ a, InStack arch s a → ¬ Written row t.m a)
    (lay : SaveLayout arch) (c : FrameCert arch prog) (chain : ChainUp arch prog s)
    (top : t.stackTop = s.stackTop) (below : (t.m.regs arch.spReg).toNat ≤ (s.m.regs arch.spReg).toNat)
    (cb : CallBack arch abi prog row t t') : SameRoots arch prog s t t' := by
  intro i x b hi hx hl
  have htz := s.stackTop.isLt
  obtain ⟨hi', h1b, h2b, hi8, htop⟩ := slotRoot_in lay c chain hi hx hl
  have w := read64_of_aligned (m := t.m.mem) (m' := t'.m.mem) (by omega) chain.1 hi8
    (fun a ha1 ha2 ha8 => word_nc hc noW top below cb a ⟨ha1, by omega⟩ ha8) h1b h2b
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at w
  exact w

/-- **A row that does not collect leaves the roots of the caller's own frame as they are** (`RootsMove`). -/
theorem rootsMove_nc {t t' : MachEv.State World} (hc : row.collects = false)
    (noW : ∀ a, InStack arch t a → ¬ Written row t.m a)
    (lay : SaveLayout arch) (c : FrameCert arch prog) (chain : ChainUp arch prog t)
    (cb : CallBack arch abi prog row t t') : RootsMove arch abi prog row t t' := by
  have hh := cb.heap
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hh
  obtain ⟨csrs, -, repr, -⟩ := hh
  have same : ∀ l ∈ ownRoots arch prog t, t'.read l = t.read l := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    cases x with
    | reg r => exact csrs r (regRoot_csr (s := t) (i := 0) c hx)
    | slot off =>
      exact sameRoots_nc hc noW lay c chain rfl (Nat.le_refl _) cb 0 (.slot off)
        (t.m.regs arch.spReg + BitVec.ofNat 64 off) (Nat.zero_le _) hx (by simp [lvlLoc, FLoc.at])
  exact ⟨fun r hr _ => csrs r hr, fun l hl v hv => by rw [same l hl]; exact repr _ v hv, id, fun _ _ => rfl,
    fun l hl _ => same l hl⟩

/-- **`call` for a row that does not collect** (a runtime call, the frame up or, at the growth, down): the
stack and every representation are kept, so the caller's roots in the stack read the same (`sameRoots_nc`). Its
`CallBack` does not speak of the process parts (`procs`: from `RowSat`). -/
theorem kept_call_nc {s t t' : MachEv.State World} (hc : row.collects = false)
    (noW : ∀ a, InStack arch s a → ¬ Written row t.m a)
    (lay : SaveLayout arch) (c : FrameCert arch prog)
    (chain : ChainUp arch prog s)
    (h : Kept arch abi prog s t) (below : (t.m.regs arch.spReg).toNat ≤ (s.m.regs arch.spReg).toNat)
    (cb : CallBack arch abi prog row t t') (sl : StackLim abi t t')
    (lims : t'.stackTop = t.stackTop ∧ t'.stackLo = t.stackLo)
    (procs : WordsKeep (heapView arch prog t) (heapView arch prog t') t.proc.mailbox t'.proc.mailbox ∧
      WordsKeep (heapView arch prog t) (heapView arch prog t') (t.proc.dict.map Prod.fst) (t'.proc.dict.map Prod.fst) ∧
      WordsKeep (heapView arch prog t) (heapView arch prog t') (t.proc.dict.map Prod.snd) (t'.proc.dict.map Prod.snd) ∧
      WordsKeep (heapView arch prog t) (heapView arch prog t') t.proc.peers t'.proc.peers) :
    Kept arch abi prog s t' := by
  have hh := cb.heap
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hh
  obtain ⟨-, -, repr, -⟩ := hh
  refine ⟨cb.frames.trans h.frames, cb.ctx.trans h.ctx, cb.ctxAddr.trans h.ctxAddr, fun a ha h8 => ?_,
    fun i x v b hi hx hl hv => ?_, ⟨wordsKeep_trans h.procs.1 procs.1, wordsKeep_trans h.procs.2.1 procs.2.1,
      wordsKeep_trans h.procs.2.2.1 procs.2.2.1, wordsKeep_trans h.procs.2.2.2 procs.2.2.2⟩,
    stackLim_trans h.slim sl, lims.1.trans h.lims.1, lims.2.trans h.lims.2⟩
  · rw [word_nc hc noW h.lims.1 below cb a ha h8]; exact h.stack a ha h8
  · rw [sameRoots_nc hc noW lay c chain h.lims.1 below cb i x b hi hx hl]
    exact repr _ v (h.roots i x v b hi hx hl hv)

/-! ## What the call edge asks of the caller's roots (`CalleeEntry.kept_callFunc`; LV) -/

/-- **`slotsIn`**: every slot root of the caller's levels lies in its live stack. -/
theorem slotsIn_of (lay : SaveLayout arch) (c : FrameCert arch prog) {s : MachEv.State World}
    (g : ChainUp arch prog s) : ∀ i x b, i ≤ s.frames.length → x ∈ rowAt prog s i →
      lvlLoc arch prog s 0 i x = .slot b → InStack arch s b.toNat := by
  intro i x b hi hx hl
  obtain ⟨hi', h1, h2, -, h4⟩ := slotRoot_in lay c g hi hx hl
  exact ⟨h1, by omega⟩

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
  rcases h with h | h | h | ⟨i, h⟩
  · exact k r (.inl h)
  · exact k r (.inr (.inl h))
  · exact k r (.inr (.inr h))
  · exact k r (.inl (regRoot_csr c h))

/-! ## What a pending call's state carries -/

/-- **A state at a call site, as the frames see it** (`KeptChain`'s `Site`): the activation chain below
it, its frame up (or none), the machine separated, SP above `stackLo`. -/
structure SiteOk (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (s : MachEv.State World) : Prop where
  chain : ChainUp arch prog s
  up : FrameUp arch prog s
  sep : Separated arch abi s
  lo : s.stackLo.toNat ≤ (s.m.regs arch.spReg).toNat

/-- `kept_call` and `entry_back` from the two layers' `SiteOk` and the position between them. -/
theorem kept_call_site (hc : row.collects = true) (noW : ∀ m, row.writtenSlots m = [])
    (lay : SaveLayout arch) (c : FrameCert arch prog)
    {s t t' : MachEv.State World} (hs : SiteOk arch abi prog s) (h : Kept arch abi prog s t)
    (at_ : AtCall arch prog s t) (ht : SiteOk arch abi prog t)
    (cb : CallBack arch abi prog row t t') (sl : StackLim abi t t')
    (lims : t'.stackTop = t.stackTop ∧ t'.stackLo = t.stackLo) :
    Kept arch abi prog s t' ∧ EntryBack arch abi prog s t t' :=
  ⟨kept_call hc (fun _ _ ⟨_, _, hw, _⟩ => by simp [noW] at hw) lay c hs.chain hs.up h at_ ht.sep ht.lo cb sl lims,
    fun _ ent homes =>
      entry_back hc (fun _ _ _ ⟨_, _, hw, _⟩ => by simp [noW] at hw) lay c hs.chain hs.up h at_ ht.sep ht.lo cb ent
        homes⟩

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
    {eC : Nat → BitVec 64} (ent : EntryHalf arch abi prog eC s t) (back : ∀ r ∈ arch.csrs, t.m.regs r = eC r)
    (e : MachEvStep arch abi prog tbl runtime t tr t') (hf : t'.frames = s.frames)
    (hpc : t'.m.pc = s.m.pc + 1) :
    CallBack arch abi prog row s t' ∧ StackLim abi s t' :=
  kept_exit hr c k rs hs.up h ent back e hf hpc

open BeamcProofs.RouteB.Checker.CutWhole in
/-- **A return edge pops the stack relation** (`stackK_pop` with its `exit` and `call` proved): what is
left of a return is the source's step and the outcome. -/
theorem stackK_return {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi} (hr : CalleeRow row)
    (lay : SaveLayout P.arch) (c : FrameCert P.arch P.prog) (rk : RetKeeps P.arch)
    (rs : P.arch.spReg ≠ P.arch.retReg) {k : Kont World} {ks : List (Kont World)}
    {σs σs' : BeamcProofs.Spec.FullMachine.State World} {σt σt' : MachEv.State World} {tr : Trace}
    (h : StackK P mabi R row (SiteOk P.arch mabi P.prog) (AtCall P.arch P.prog) (k :: ks) σs σt)
    (hs : σs.stack = k.cont :: σs'.stack)
    {eC : Nat → BitVec 64} (ent : EntryHalf P.arch mabi P.prog eC k.call σt)
    (back : ∀ r ∈ P.arch.csrs, σt.m.regs r = eC r)
    (e : MachEvStep P.arch mabi P.prog tbl runtime σt tr σt') (hf : σt'.frames = k.call.frames)
    (hpc : σt'.m.pc = k.call.m.pc + 1) :
    TgtBack P mabi row k σt' ∧ ResumeOk P mabi R row k ∧
      StackK P mabi R row (SiteOk P.arch mabi P.prog) (AtCall P.arch P.prog) ks σs' σt' ∧
      (EntryCsr P mabi k.entryCsr ks k.call → EntryCsr P mabi (homeCsr P.arch P.prog σt') ks σt') :=
  stackK_pop h hs (stack_step e) (fun kp st => kept_exit_site hr c rk rs st kp ent back e hf hpc)
    (fun _ kp ss at_ st cb sl lm => kept_call_site hr.collects hr.noSlots lay c ss kp at_ st cb sl lm)

end BeamcProofs.RouteB.Checker.CalleeRun

/-
L1 Ext port: `SplitCodeExt.entry`, `landOk` and `inv` — the reachable states of
`U = programExt p[u]`.

Every row of `U` lies in the rows of one placed function `h`, its local successors are the next
row or block starts of `h`, and its local calls enter function bases (`row_shape`). A block start
or a function base lies in no chain interior (`start_safe`), and the row at or before an interior
point is a chain row of `U`, a primitive (`bad_rows`). So on every reachable state (`Good`):
* every handler (and caught handler) of every frame lands in the frame's own function, outside
  every chain interior;
* every saved caller resumes outside every chain interior, its protected-call handler lands in
  its function outside every chain interior, and its return slots are written by the row that
  saved it, so they are clean.
A step (`frameStep_lands` with the targets of the row) keeps `Good` and lands on the row after a
primitive, at its own point, or outside every chain interior.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideRowOkExt
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideCodeExt
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideStepExt
import BeamcProofs.RouteB.Checker.CertClosed

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ReachExt

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa
open BeamcProofs.Spec.FullSsa.Frame
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open StepExt (StartReachable)
open Outer Pad Rows3 Congr Twin Sites LinkCongr ProgramLevel Dispatch Step Chain Chains Code PointsExt
open BeamcProofs.Refine.FrameTargets (Lands LocalAt ContIn FrameIn frameStep_lands Entries
  localTargets callTargets)
open BeamcProofs.RouteB.Checker.Placement (fend blockPc_add_base EntryPoint calleeEntry_point
  funs_point funs_point_with findEntry_mem)
open BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.WritesExt
open BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.BlockOkOf (allWrites termAllWrites)

/-! ## Owners of rows -/

/-- `hb` is a placed function of module `m` whose rows hold `x`. -/
def Own (q : ssa.SsaProgram) (m x : Nat) (hb : ssa.SsaFunction × Nat) : Prop :=
  hb ∈ moduleLayout q m ∧ hb.2 ≤ x ∧ x < fend hb

theorem own_unique {q : ssa.SsaProgram} {m x : Nat} {a b : ssa.SsaFunction × Nat}
    (ha : Own q m x a) (hb : Own q m x b) : a = b := by
  obtain ⟨ma, la, ra⟩ := ha
  obtain ⟨mb, lb, rb⟩ := hb
  have e := placed_unique
    (show (a.1, a.2) ∈ placeFunctions (q.functions.val.filter fun f => f.mod_atom.val == m) 0 from ma)
    (show (b.1, b.2) ∈ placeFunctions (q.functions.val.filter fun f => f.mod_atom.val == m) 0 from mb)
    la ra lb rb
  exact Prod.ext e.1 e.2

/-- `x` and `y` are rows of one placed function of module `m`. -/
def SameFn (q : ssa.SsaProgram) (m x y : Nat) : Prop := ∃ hb, Own q m x hb ∧ Own q m y hb

theorem SameFn.trans {q : ssa.SsaProgram} {m x y z : Nat} (a : SameFn q m x y) (b : SameFn q m y z) :
    SameFn q m x z := by
  obtain ⟨h1, x1, y1⟩ := a
  obtain ⟨h2, y2, z2⟩ := b
  obtain rfl := own_unique y1 y2
  exact ⟨h1, x1, z2⟩

theorem SameFn.symm {q : ssa.SsaProgram} {m x y : Nat} (a : SameFn q m x y) : SameFn q m y x := by
  obtain ⟨h, a, b⟩ := a
  exact ⟨h, b, a⟩

variable {p : ssa.SsaProgram} {sl : Usize} {f g u : ssa.SsaFunction}

/-- Two rows of one function are on the same side of the placement of `u`. -/
theorem same_of_sameFn {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {external : FullMachine.Exports} {UU : FullSsa.Program}
    (hU : programExt (replaceFunction p sl u) external funIndex = some UU) {m x y : Nat}
    (h : SameFn (replaceFunction p sl u) m x y) :
    Scrub.Same (In := In p sl u) ⟨m, x⟩ ⟨m, y⟩ := by
  obtain ⟨⟨k, base⟩, ⟨mem, lx, rx⟩, ⟨-, ly, ry⟩⟩ := h
  have ix := RowOkExt.in_range_iff hU mem lx rx
  have iy := RowOkExt.in_range_iff hU mem ly ry
  exact ix.trans iy.symm

/-! ## The targets of a row of `programExt` -/

/-- **The targets of a row**: the row lies in a placed function, its local successors are the
next row or block starts of that function, and its local calls enter link entries. -/
theorem row_shape {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {input : ssa.SsaProgram} {external : Exports} {source : FullSsa.Program}
    (before : programExt input external funIndex = some source) {m pc : Nat} {row : FullSsa.Block}
    (read : (source.blocks m)[pc]? = some row) :
    ∃ h base, Own input m pc (h, base) ∧
      (∀ t ∈ localTargets pc row, Own input m t (h, base) ∧ (t = pc + 1 ∨ BlockStart h base t)) ∧
      ∀ t ∈ callTargets row, CalleeEntry (programLink input funIndex) m t := by
  obtain ⟨h, base, old, -, moduleEq, location, oldLink, -, low, cell⟩ :=
    programExt_pc_origin before read
  subst moduleEq
  obtain ⟨n, b, index, rowAt, atPc, origin⟩ :=
    functionExt_position old.entryRead old.lowered (offset := pc - base) cell
  have ends := terminator_before_end (base := base) rowAt
  have startIn : ∀ t, BlockStart h base t → base ≤ t ∧ t < fend (h, base) := by
    rintro t ⟨b', blk, hb, rfl⟩
    have := terminator_before_end (base := base) hb
    rw [blockPc_add_base] at this ⊢
    unfold fend; dsimp only
    rw [blockPc_add_base]
    omega
  have loc : (h, base) ∈ moduleLayout input h.mod_atom.val := location
  have pcIn : pc < fend (h, base) := by
    unfold fend; dsimp only
    rcases origin with ⟨i, instrAt, -⟩ | ⟨last, -⟩
    · have := (List.getElem?_eq_some_iff.mp instrAt).1
      omega
    · omega
  refine ⟨h, base, ⟨loc, low, pcIn⟩, ?_, ?_⟩
  · rcases origin with ⟨i, instrAt, translated⟩ | ⟨last, translated⟩
    · have inside := (List.getElem?_eq_some_iff.mp instrAt).1
      have resumeIn : ∀ r, resumeAt h base old.entry.params.val b index = some r →
          BlockStart h base r.target := by
        intro r hr
        unfold resumeAt at hr
        split at hr
        · obtain ⟨b', blk, hb, hpc⟩ := resumeEdge_in_func hr
          exact ⟨b', blk, hb, hpc⟩
        · cases hr
      obtain ⟨locals, -⟩ := instrExt_row (pc := pc) resumeIn translated
      intro t ht
      rcases locals t ht with rfl | start
      · refine ⟨⟨loc, by omega, ?_⟩, .inl rfl⟩
        unfold fend; dsimp only; omega
      · exact ⟨⟨loc, startIn t start⟩, .inr start⟩
    · have pcEq : base + (pc - base) = pc := by omega
      rw [pcEq] at translated
      obtain ⟨locals, -⟩ := termBlockExt_row translated
      intro t ht
      exact ⟨⟨loc, startIn t (locals t ht)⟩, .inr (locals t ht)⟩
  · rcases origin with ⟨i, instrAt, translated⟩ | ⟨last, translated⟩
    · have resumeIn : ∀ r, resumeAt h base old.entry.params.val b index = some r →
          BlockStart h base r.target := by
        intro r hr
        unfold resumeAt at hr
        split at hr
        · obtain ⟨b', blk, hb, hpc⟩ := resumeEdge_in_func hr
          exact ⟨b', blk, hb, hpc⟩
        · cases hr
      obtain ⟨-, calls⟩ := instrExt_row (pc := pc) resumeIn translated
      intro t ht; rw [← oldLink]; exact calls t ht
    · have pcEq : base + (pc - base) = pc := by omega
      rw [pcEq] at translated
      obtain ⟨-, calls⟩ := termBlockExt_row translated
      intro t ht; rw [← oldLink]; exact calls t ht

/-! ## Chain interiors -/

section
variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (s : Setup p sl f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}
  (hT : programExt (replaceFunction p sl g) external funIndex = some TT)
  (hU : programExt (replaceFunction p sl u) external funIndex = some UU) (ff : FFacts f)
  {World : Type} (runtime : Runtime World)

/-- The chain interiors. -/
def Bad (pt : FullMachine.Point) : Prop := ∃ c, ChainsExt.chainsOf s hT ff runtime c ∧ c.Interior pt

variable {s hT ff runtime}

theorem chain_shape {c : ChainSite} (hc : ChainsExt.chainsOf s hT ff runtime c) :
    ∃ base b, ∃ (_ : b < f.blocks.val.length), ∃ site, site ∈ s.sitesAt b ∧
      (u, base) ∈ moduleLayout (replaceFunction p sl u) u.mod_atom.val ∧
      c.m = g.mod_atom.val ∧ c.a = blockPc g base b + site.k ∧ c.rows.length = site.len := by
  obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
  refine ⟨base, b, hb, site, hs, placedU, rfl, rfl, ?_⟩
  simp only [siteChain, Site.len]
  rw [(Classical.choice (ChainsExt.site_chainOut s hT ff placed heb hb hs runtime)).length,
    Chains.deref_val]

/-- **A block start of a placed function lies in no chain's interior.** -/
theorem start_safe {c : ChainSite} (hc : ChainsExt.chainsOf s hT ff runtime c)
    {m : Nat} {h : ssa.SsaFunction} {bh tb : Nat}
    (placed : (h, bh) ∈ moduleLayout (replaceFunction p sl u) m) (ht : tb < h.blocks.val.length) :
    ¬ c.Interior ⟨m, blockPc h bh tb⟩ := by
  intro hint
  obtain ⟨base, b, hb, site, hs, placedU, hm, ha, hlen⟩ := chain_shape hc
  obtain ⟨im, lo, hi⟩ := hint
  simp only at im lo hi
  rw [ha] at lo hi
  rw [hlen] at hi
  have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
  obtain ⟨fit, pos⟩ := site_fits s hb hs
  simp only [Site.len] at fit pos hi
  have sl' := s.sameLayout
  have umod : u.mod_atom.val = m := by rw [sl'.mod, im, hm]
  have bz : ∀ (k : ssa.SsaFunction) bs, blockPc k bs 0 = bs := fun _ _ => by simp [blockPc]
  have mU := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc_mono (f := g) (base := base) (Nat.zero_le b)
  have eU := BeamcProofs.Opt.Extracted.CoreToFullSsa.terminator_before_end (f := g) (base := base)
    (List.getElem?_eq_getElem hg)
  have mH := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc_mono (f := h) (base := bh) (Nat.zero_le tb)
  have eH := BeamcProofs.Opt.Extracted.CoreToFullSsa.terminator_before_end (f := h) (base := bh)
    (List.getElem?_eq_getElem ht)
  rw [bz] at mU mH
  have uEnd : blockPc u base u.blocks.val.length = blockPc g base g.blocks.val.length := by
    rw [sl'.blockPc, s.ulen]
  have hpl : (u, base) ∈ placeFunctions ((replaceFunction p sl u).functions.val.filter
      fun f => f.mod_atom.val == m) 0 := by rw [← umod]; exact placedU
  have hph : (h, bh) ∈ placeFunctions ((replaceFunction p sl u).functions.val.filter
      fun f => f.mod_atom.val == m) 0 := placed
  obtain ⟨rfl, rfl⟩ := placed_unique hpl hph (pc := blockPc h bh tb) (by omega) (by omega)
    (by omega) (by omega)
  rw [sl'.blockPc] at lo hi
  have htg : tb < g.blocks.val.length := by rw [← s.ulen]; exact ht
  obtain ⟨-, hrow⟩ := BeamcProofs.Opt.Extracted.Bsm.blockPc_row_inj (f := g) (base := base)
    (List.getElem?_eq_getElem htg) (Nat.zero_le _) (List.getElem?_eq_getElem hg)
    (show blockPc g base tb - blockPc g base b ≤ _ by omega) (by omega)
  omega

theorem blockStart_safe {m : Nat} {h : ssa.SsaFunction} {bh t : Nat}
    (placed : (h, bh) ∈ moduleLayout (replaceFunction p sl u) m) (ht : BlockStart h bh t) :
    ¬ Bad s hT ff runtime ⟨m, t⟩ := by
  rintro ⟨c, hc, hint⟩
  obtain ⟨tb, blk, hb, rfl⟩ := ht
  exact start_safe hc placed (List.getElem?_eq_some_iff.mp hb).1 hint

include hU in
/-- A function base of a placed function lies in no chain's interior. -/
theorem base_safe {m : Nat} {h : ssa.SsaFunction} {bh : Nat}
    (placed : (h, bh) ∈ moduleLayout (replaceFunction p sl u) m) :
    ¬ Bad s hT ff runtime ⟨m, bh⟩ := by
  have ne := EntryFitExt.layout_nonempty hU placed
  obtain ⟨b0, hb0⟩ := List.exists_mem_of_ne_nil _ ne
  have := blockStart_safe (s := s) (hT := hT) (ff := ff) (runtime := runtime) placed
    (t := bh) ⟨0, h.blocks.val[0]'(List.length_pos_iff.mpr ne), by simp, by simp [blockPc]⟩
  exact this

include hU in
theorem entryPoint_safe {pt : FullMachine.Point} (h : EntryPoint (replaceFunction p sl u) pt) :
    ¬ Bad s hT ff runtime pt := by
  rcases h with ⟨⟨k, bh⟩, mem, rfl⟩ | empty
  · exact base_safe hU mem
  · rintro ⟨c, hc, im, -, -⟩
    obtain ⟨base, -, -, -, -, placedU, hm, -, -⟩ := chain_shape hc
    have umod : u.mod_atom.val = pt.modAtom := by rw [s.sameLayout.mod, im, hm]
    rw [umod, empty] at placedU
    cases placedU

include hU in
/-- **The rows at and before an interior point are chain rows of `U`, primitives.** -/
theorem bad_rows (nh : ChainsExt.NoHandlerFail s) {m x : Nat} (bad : Bad s hT ff runtime ⟨m, x⟩) :
    (∃ b, (UU.blocks m)[x]? = some (.prim b)) ∧ 0 < x ∧ ∃ b, (UU.blocks m)[x - 1]? = some (.prim b) := by
  obtain ⟨c, hc, im, lo, hi⟩ := bad
  simp only at im lo hi
  have rows := ChainsExt.chain_uRow s hT hU ff nh hc
  have r1 := rows (x - c.a) (by omega)
  have r0 := rows (x - 1 - c.a) (by omega)
  rw [show c.a + (x - c.a) = x by omega, ← im] at r1
  rw [show c.a + (x - 1 - c.a) = x - 1 by omega, ← im] at r0
  exact ⟨⟨_, r1⟩, by omega, ⟨_, r0⟩⟩

end


/-! ## What a frame step saves and keeps -/

section Frames
variable {World : Type}

/-- The callers a frame outcome saves. -/
def pushed : FrameOut World → List Continuation
  | .next _ _ pu _ | .blocked _ _ pu _ => pu
  | _ => []

/-- Every saved caller's return slots are among `W`. -/
def PushW (W : List Nat) (x : FrameOut World) : Prop :=
  ∀ c ∈ pushed x, ∀ d ∈ c.workerDsts.getD [c.dst], d ∈ W

variable {W : List Nat}

theorem pushW_of_nil {x : FrameOut World} (h : pushed x = []) : PushW W x := by
  intro c hc; rw [h] at hc; cases hc

theorem pushW_prepend {x : FrameOut World} (tr : Trace) (h : PushW W x) : PushW W (x.prepend tr) := by
  cases x <;> exact h

theorem pushW_ofState (tr : Trace) (s : State World) : PushW W (FrameOut.ofState tr s) :=
  pushW_of_nil rfl

theorem pushW_fJump (runtime : Runtime World) (s : State World) (t : Nat) :
    PushW W (fJump runtime s t) := by
  unfold fJump; split <;> exact pushW_ofState _ _

theorem pushW_unwind (process : Process World) (exc : Exception) (fr : Frame) :
    PushW W (unwindFrame process exc fr) := by
  unfold unwindFrame; split <;> exact pushW_of_nil rfl

theorem pushW_execEdge (runtime : Runtime World) (s : State World) (e : Edge) :
    PushW W (fExecEdge runtime s e) := by
  unfold fExecEdge; split
  · exact pushW_of_nil rfl
  · exact pushW_fJump _ _ _

theorem pushW_enterCall {s : State World} {pt : FullMachine.Point} {args : List FullVal} {mode : CallMode}
    (hw : ∀ d ∈ mode.writes, d ∈ W) : PushW W (fEnterCall s pt args mode) := by
  intro c hc d hd
  cases mode with
  | tail => simp [fEnterCall, pushed] at hc
  | keep dst =>
    simp only [fEnterCall, pushed, List.mem_singleton] at hc
    subst hc
    simp only [Option.getD_none, List.mem_singleton] at hd
    subst hd
    exact hw _ (by simp [CallMode.writes])
  | keepMany dsts =>
    simp only [fEnterCall, pushed, List.mem_singleton] at hc
    subst hc
    simp only [Option.getD_some] at hd
    exact hw _ (by simpa [CallMode.writes] using hd)

theorem pushW_returnCall (s : State World) (mode : CallMode) (v : FullVal) :
    PushW W (fReturnCall s mode v) := by
  unfold fReturnCall; split <;> exact pushW_of_nil rfl

theorem pushW_invokeResolved {runtime : Runtime World} {exports : Exports} {s : State World}
    {ma fa : Nat} {args : List FullVal} {mode : CallMode} (hw : ∀ d ∈ mode.writes, d ∈ W) :
    PushW W (fInvokeResolved runtime exports s ma fa args mode) := by
  unfold fInvokeResolved
  split
  · exact pushW_enterCall hw
  · apply pushW_prepend
    split
    · exact pushW_returnCall _ _ _
    · exact pushW_unwind _ _ _
  · exact pushW_unwind _ _ _

theorem pushW_enterLocalFun {runtime : Runtime World} {funs : FunEntries} {s : State World} {funVal : FullVal}
    {m index arity : Nat} {captures args : List FullVal} {mode : CallMode} (hw : ∀ d ∈ mode.writes, d ∈ W) :
    PushW W (fEnterLocalFun runtime funs s funVal m index arity captures args mode) := by
  unfold fEnterLocalFun
  split
  · exact pushW_unwind _ _ _
  · split
    · split
      · exact pushW_enterCall hw
      · exact pushW_unwind _ _ _
    · exact pushW_unwind _ _ _

theorem pushW_invokeExport {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {s : State World} {ma fa : Nat} {args : List FullVal} {mode : CallMode} (hw : ∀ d ∈ mode.writes, d ∈ W) :
    PushW W (fInvokeExport runtime exports funs s ma fa args mode) := by
  unfold fInvokeExport
  split
  · split
    · dsimp only
      exact pushW_prepend _ (pushW_prepend _ (pushW_invokeResolved hw))
    · dsimp only
      exact pushW_prepend _ (pushW_prepend _ (pushW_enterLocalFun hw))
    · dsimp only
      exact pushW_prepend _ (pushW_prepend _ (pushW_unwind _ _ _))
  · exact pushW_invokeResolved hw

theorem pushW_callLocal {runtime : Runtime World} {s : State World} {pc : Nat} {args : List FullVal}
    {mode : CallMode} (hw : ∀ d ∈ mode.writes, d ∈ W) : PushW W (fCallLocal runtime s pc args mode) := by
  unfold fCallLocal State.charge
  dsimp only
  exact pushW_prepend _ (pushW_enterCall hw)

theorem pushW_callExt {runtime : Runtime World} {exports : Exports} {funs : FunEntries} {s : State World}
    {ma fa : Nat} {args : List FullVal} {mode : CallMode} (hw : ∀ d ∈ mode.writes, d ∈ W) :
    PushW W (fCallExt runtime exports funs s ma fa args mode) := by
  unfold fCallExt State.charge
  dsimp only
  exact pushW_prepend _ (pushW_invokeExport hw)

theorem pushW_apply {runtime : Runtime World} {exports : Exports} {funs : FunEntries} {s : State World}
    {mv fv : FullVal} {args : List FullVal} {mode : CallMode} (hw : ∀ d ∈ mode.writes, d ∈ W) :
    PushW W (fApply runtime exports funs s mv fv args mode) := by
  unfold fApply State.charge
  dsimp only
  apply pushW_prepend
  split
  · exact pushW_prepend _ (pushW_invokeExport hw)
  · exact pushW_unwind _ _ _

theorem pushW_callFun {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {s : State World} {fv : FullVal} {args : List FullVal} {mode : CallMode}
    (hw : ∀ d ∈ mode.writes, d ∈ W) : PushW W (fCallFun runtime exports funs s fv args mode) := by
  unfold fCallFun State.charge
  dsimp only
  apply pushW_prepend
  split
  · apply pushW_prepend
    split
    · split
      · exact pushW_unwind _ _ _
      · split
        · split
          · exact pushW_enterCall hw
          · exact pushW_unwind _ _ _
        · exact pushW_unwind _ _ _
    · split
      · exact pushW_invokeExport hw
      · exact pushW_unwind _ _ _
    · exact pushW_unwind _ _ _
  · exact pushW_unwind _ _ _

theorem pushW_waitTimeout (runtime : Runtime World) (s : State World) (resume : Nat) (v : FullVal) :
    PushW W (fWaitTimeout runtime s resume v) := by
  unfold fWaitTimeout
  repeat' (first | split | dsimp only)
  all_goals first
    | exact pushW_of_nil rfl
    | exact pushW_unwind _ _ _
    | exact pushW_fJump _ _ _
    | exact pushW_prepend _ (pushW_fJump _ _ _)

theorem pushW_popHandler (s : State World) (slot : Nat) (kind : HandlerKind) :
    PushW W (fPopHandler s slot kind) := by
  unfold fPopHandler
  repeat' split
  all_goals exact pushW_of_nil rfl

theorem pushW_execTerm (runtime : Runtime World) (p : FullSsa.Program) (s : State World) (t : Term)
    (hw : ∀ d ∈ termAllWrites t, d ∈ W) : PushW W (fExecTerm runtime p s t) := by
  have mw : ∀ {mode : CallMode}, termAllWrites t = mode.writes → ∀ d ∈ mode.writes, d ∈ W :=
    fun e d hd => hw d (by rw [e]; exact hd)
  cases t with
  | callDirect x args mode =>
    simp only [fExecTerm]; split
    · exact pushW_callLocal (mw rfl)
    · exact pushW_of_nil rfl
  | callWorker x params args mode =>
    simp only [fExecTerm]; split
    · split
      · exact pushW_callLocal (mw rfl)
      · exact pushW_of_nil rfl
    · exact pushW_of_nil rfl
  | callImport ma fa args mode =>
    simp only [fExecTerm]; split
    · exact pushW_callExt (mw rfl)
    · exact pushW_of_nil rfl
  | callClosure fo args mode =>
    simp only [fExecTerm]; split
    · exact pushW_callFun (mw rfl)
    · exact pushW_of_nil rfl
  | callApply mo fo args mode =>
    simp only [fExecTerm]; split
    · exact pushW_apply (mw rfl)
    · exact pushW_of_nil rfl
  | branch x => exact pushW_fJump _ _ _
  | recvWait r o =>
    simp only [fExecTerm]; split
    · exact pushW_waitTimeout _ _ _ _
    · exact pushW_of_nil rfl
  | recvWaitForever r => exact pushW_waitTimeout _ _ _ _
  | removeTry slot => exact pushW_popHandler _ _ _
  | finishCatch slot =>
    simp only [fExecTerm, fCatchEnd]
    repeat' split
    all_goals first | exact pushW_of_nil rfl | exact pushW_popHandler _ _ _
  | condBr c yes no =>
    simp only [fExecTerm]
    repeat' split
    all_goals first | exact pushW_of_nil rfl | exact pushW_execEdge _ _ _
  | _ =>
    simp only [fExecTerm, fPushHandler, fTryCase, State.charge]
    repeat' split
    all_goals first | exact pushW_of_nil rfl | exact pushW_unwind _ _ _

theorem pushW_finishCaughtCall {handler : Handler} {x : FrameOut World} (inner : PushW W x) :
    PushW W (fFinishCaughtCall handler x) := by
  cases x with
  | next tr fr pu π =>
    simp only [fFinishCaughtCall, FrameOut.resume, List.append_nil]
    intro c hc d hd
    simp only [pushed, List.mem_map] at hc
    obtain ⟨c0, member, rfl⟩ := hc
    exact inner c0 member d hd
  | blocked tr fr pu π =>
    simp only [fFinishCaughtCall, FrameOut.resume, List.append_nil]
    exact inner
  | ret tr vs π =>
    rcases vs with _ | ⟨v, _ | ⟨v2, vs⟩⟩ <;> rcases tr with _ | ⟨e, tr⟩ <;> exact pushW_of_nil rfl
  | raise tr exc π => rcases tr with _ | ⟨e, tr⟩ <;> exact pushW_of_nil rfl
  | final tr fin => exact pushW_of_nil rfl
  | stuck => exact pushW_of_nil rfl

theorem pushW_execWait (runtime : Runtime World) (s : State World) (v : FullVal)
    (timedOut : Option Nat) (resume : Edge) : PushW W (fExecWait runtime s v timedOut resume) := by
  unfold fExecWait
  have w := pushW_waitTimeout (W := W) runtime s s.advance.frame.point.pc v
  cases hw : fWaitTimeout runtime s s.advance.frame.point.pc v with
  | next trace frame pu process =>
    dsimp only
    split
    · exact pushW_ofState _ _
    · split
      · exact pushW_ofState _ _
      · exact pushW_prepend _ (pushW_execEdge _ _ _)
  | blocked => rw [hw] at w; exact w
  | ret => exact pushW_of_nil rfl
  | raise => exact pushW_of_nil rfl
  | final => exact pushW_of_nil rfl
  | stuck => exact pushW_of_nil rfl

theorem pushW_execExt (runtime : Runtime World) (p : FullSsa.Program) (s : State World) (b : ExtBlock)
    (hw : ∀ d ∈ allWrites (.ext b), d ∈ W) : PushW W (fExecExt runtime p s b) := by
  cases b with
  | caughtCall call handler =>
    simp only [fExecExt]
    split
    · exact pushW_of_nil rfl
    · exact pushW_finishCaughtCall (pushW_execTerm _ _ _ _ (fun d hd => hw d hd))
  | recvWait duration timedOut resume =>
    simp only [fExecExt]
    split
    · exact pushW_execWait _ _ _ _ _
    · exact pushW_of_nil rfl
  | recvWaitForever resume => exact pushW_execWait _ _ _ _ _
  | nifStart modOp funOp arityOp args writes boxed =>
    simp only [fExecExt]
    repeat' (first | split | dsimp only)
    all_goals first
      | exact pushW_of_nil rfl
      | exact pushW_apply (fun d hd => by simp [CallMode.writes] at hd)
  | select kind value cases fallback =>
    simp only [fExecExt]
    split
    · exact pushW_of_nil rfl
    · exact pushW_execEdge _ _ _
  | _ =>
    simp only [fExecExt, fExecExtPrimitive, fExceptionEdge]
    repeat' (first | split | dsimp only)
    all_goals first
      | exact pushW_of_nil rfl
      | exact pushW_prepend _ (pushW_fJump _ _ _)
      | exact pushW_prepend _ (pushW_unwind _ _ _)
      | exact pushW_prepend _ (pushW_of_nil rfl)

/-- A primitive row keeps no new caller, lands on the next row, its failure target or a handler of
the frame, and keeps only handlers the frame had. -/
def PrimOk (fr0 : Frame) (b : PrimBlock) : FrameOut World → Prop
  | .next _ fr pu _ | .blocked _ fr pu _ =>
    pu = [] ∧ fr.point.modAtom = fr0.point.modAtom ∧
      (fr.point.pc = fr0.point.pc + 1 ∨ fr.point.pc ∈ b.failBlock.toList ∨
        ∃ hd ∈ fr0.handlers, fr.point.pc = hd.target) ∧
      (∀ hd ∈ fr.handlers, hd ∈ fr0.handlers) ∧
      (∀ hd e, fr.caught = some (hd, e) → hd ∈ fr0.handlers ∨ ∃ e', fr0.caught = some (hd, e'))
  | _ => True

theorem primOk_next {fr0 : Frame} {b : PrimBlock} {tr : Trace} {fr : Frame} {pu : List Continuation}
    {π : Process World} (h1 : pu = []) (h2 : fr.point.modAtom = fr0.point.modAtom)
    (h3 : fr.point.pc = fr0.point.pc + 1 ∨ fr.point.pc ∈ b.failBlock.toList ∨
        ∃ hd ∈ fr0.handlers, fr.point.pc = hd.target)
    (h4 : ∀ hd ∈ fr.handlers, hd ∈ fr0.handlers)
    (h5 : ∀ hd e, fr.caught = some (hd, e) → hd ∈ fr0.handlers ∨ ∃ e', fr0.caught = some (hd, e')) :
    PrimOk fr0 b (.next tr fr pu π) := by
  simp only [PrimOk]; exact ⟨h1, h2, h3, h4, h5⟩

theorem primOk_prepend {fr0 : Frame} {b : PrimBlock} {x : FrameOut World} (tr : Trace)
    (h : PrimOk fr0 b x) : PrimOk fr0 b (x.prepend tr) := by
  cases x <;> exact h

theorem primOk_unwind (process : Process World) (exc : Exception) (fr0 : Frame) (b : PrimBlock) :
    PrimOk fr0 b (unwindFrame process exc fr0) := by
  rcases fr0 with ⟨point, regs, handlers, caught⟩
  cases handlers with
  | nil => simp [unwindFrame, PrimOk]
  | cons hd hs =>
    refine primOk_next rfl rfl (.inr (.inr ⟨hd, by simp, rfl⟩)) ?_ ?_
    · intro x hx; exact List.mem_cons_of_mem _ hx
    · intro x e hx
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      exact .inl (by simp)

theorem primOk (runtime : Runtime World) (s : State World) (b : PrimBlock) :
    PrimOk s.frame b (fExecPrim runtime s b) := by
  unfold fExecPrim
  split
  · trivial
  · split
    · trivial
    · dsimp only
      split
      · exact primOk_next rfl rfl (.inl rfl) (fun _ h => h) (fun _ e h => .inr ⟨e, h⟩)
      · trivial
    · dsimp only
      apply primOk_prepend
      split
      · rename_i target ht
        unfold fJump
        split
        · exact primOk_next rfl rfl (.inr (.inl (by simp [ht, State.atPc]))) (fun _ h => h)
            (fun _ e h => .inr ⟨e, h⟩)
        · exact primOk_next rfl rfl (.inr (.inl (by simp [ht, State.atPc]))) (fun _ h => h)
            (fun _ e h => .inr ⟨e, h⟩)
      · exact primOk_unwind _ _ _ _

/-- **The callers a row saves return into slots the row writes.** -/
theorem pushW_exec (runtime : Runtime World) (p : FullSsa.Program) (s : State World) (row : Block) :
    PushW (allWrites row) (fExec runtime p s row) := by
  cases row with
  | prim b =>
    have h := primOk runtime s b
    simp only [fExec]
    generalize fExecPrim runtime s b = x at h
    cases x with
    | next tr fr pu π => exact pushW_of_nil h.1
    | blocked tr fr pu π => exact pushW_of_nil h.1
    | _ => exact pushW_of_nil rfl
  | control t => exact pushW_execTerm _ _ _ _ (fun d hd => hd)
  | ext b => exact pushW_execExt _ _ _ _ (fun d hd => hd)

end Frames


/-! ## The reachable invariant -/

section Reach
variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (s : Setup p sl f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}
  (hT : programExt (replaceFunction p sl g) external funIndex = some TT)
  (hU : programExt (replaceFunction p sl u) external funIndex = some UU) (ff : FFacts f)
  {World : Type} (runtime : Runtime World)

/-- A landing for a frame at `pc` of module `m`: a row of the frame's function outside every chain
interior. -/
def Tgt (m pc x : Nat) : Prop :=
  SameFn (replaceFunction p sl u) m pc x ∧ ¬ Bad s hT ff runtime ⟨m, x⟩

def GoodFrame (fr : Frame) : Prop :=
  (∀ hd ∈ fr.handlers, Tgt s hT ff runtime fr.point.modAtom fr.point.pc hd.target) ∧
    ∀ hd e, fr.caught = some (hd, e) → Tgt s hT ff runtime fr.point.modAtom fr.point.pc hd.target

def GoodCont (c : Continuation) : Prop :=
  GoodFrame s hT ff runtime c.frame ∧ ¬ Bad s hT ff runtime c.frame.point ∧
    (∀ hd, c.callHandler = some hd → Tgt s hT ff runtime c.frame.point.modAtom c.frame.point.pc hd.target) ∧
    ∀ d ∈ c.workerDsts.getD [c.dst], Scrub.Clean (In := In p sl u) (F := F f g) c.frame.point d

/-- **The invariant of the reachable states of `U`.** -/
def Good (st : State World) : Prop :=
  GoodFrame s hT ff runtime st.frame ∧ ∀ c ∈ st.stack, GoodCont s hT ff runtime c

variable {s hT ff runtime}

theorem tgt_shift {m x y t : Nat} (h : Tgt s hT ff runtime m x t) (e : SameFn (replaceFunction p sl u) m x y) :
    Tgt s hT ff runtime m y t := ⟨e.symm.trans h.1, h.2⟩

theorem sameFn_self {q : ssa.SsaProgram} {m x y : Nat} (h : SameFn q m x y) : SameFn q m y y := by
  obtain ⟨hb, -, o⟩ := h
  exact ⟨hb, o, o⟩

/-- A frame landing on one of its handlers (or a protected-call handler) `hd` keeps the invariant. -/
theorem land_good {fr : Frame} (gf : GoodFrame s hT ff runtime fr) {hd : Handler}
    (ht : Tgt s hT ff runtime fr.point.modAtom fr.point.pc hd.target) {hs : List Handler}
    (sub : ∀ x ∈ hs, x ∈ fr.handlers) (exc : Exception) :
    GoodFrame s hT ff runtime ⟨⟨fr.point.modAtom, hd.target⟩, fr.regs, hs, some (hd, exc)⟩ := by
  refine ⟨fun x hx => tgt_shift (gf.1 x (sub x hx)) ht.1, fun x e hx => ?_⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨rfl, -⟩ := hx
  exact ⟨sameFn_self ht.1, ht.2⟩

theorem unwind_good (process : Process World) (exc : Exception) :
    ∀ (stack : List Continuation) (fr : Frame), GoodFrame s hT ff runtime fr →
      (∀ c ∈ stack, GoodCont s hT ff runtime c) → ∀ {tr : Trace} {st' : State World},
      (unwind process exc fr stack = .next tr st' ∨ unwind process exc fr stack = .blocked tr st') →
      Good s hT ff runtime st' ∧ ¬ Bad s hT ff runtime st'.frame.point := by
  intro stack
  induction stack with
  | nil =>
    intro fr gf _ tr st' h
    rcases fr with ⟨point, regs, handlers, caught⟩
    cases handlers with
    | nil => rw [unwind.eq_def] at h; simp at h
    | cons hd hs =>
      rw [unwind.eq_def] at h
      simp only [TracedStep.next.injEq, reduceCtorEq, or_false] at h
      obtain ⟨-, rfl⟩ := h
      have ht := gf.1 hd (by simp)
      exact ⟨⟨land_good gf ht (fun x hx => by simp [hx]) exc, fun c hc => (by cases hc)⟩, ht.2⟩
  | cons caller rest ih =>
    intro fr gf gs tr st' h
    rcases fr with ⟨point, regs, handlers, caught⟩
    cases handlers with
    | cons hd hs =>
      rw [unwind.eq_def] at h
      simp only [TracedStep.next.injEq, reduceCtorEq, or_false] at h
      obtain ⟨-, rfl⟩ := h
      have ht := gf.1 hd (by simp)
      exact ⟨⟨land_good gf ht (fun x hx => by simp [hx]) exc, gs⟩, ht.2⟩
    | nil =>
      have gc := gs caller (by simp)
      have rest_ok : ∀ c ∈ rest, GoodCont s hT ff runtime c := fun c hc => gs c (by simp [hc])
      rw [unwind.eq_def] at h
      dsimp only at h
      cases hch : caller.callHandler with
      | some hd =>
        rw [hch] at h
        simp only [TracedStep.next.injEq, reduceCtorEq, or_false] at h
        obtain ⟨-, rfl⟩ := h
        have ht := gc.2.2.1 hd hch
        exact ⟨⟨land_good (hs := caller.frame.handlers) gc.1 ht (fun x hx => hx) exc, rest_ok⟩, ht.2⟩
      | none =>
        rw [hch] at h
        exact ih caller.frame gc.1 rest_ok h

theorem unwindCallers_good (process : Process World) (exc : Exception) (stack : List Continuation)
    (gs : ∀ c ∈ stack, GoodCont s hT ff runtime c) {tr : Trace} {st' : State World}
    (h : unwindCallers process exc stack = .next tr st' ∨ unwindCallers process exc stack = .blocked tr st') :
    Good s hT ff runtime st' ∧ ¬ Bad s hT ff runtime st'.frame.point := by
  have e : unwindCallers process exc stack =
      unwind process exc ⟨⟨0, 0⟩, fun _ => none, [], none⟩ stack := by
    rw [unwind.eq_def]
    cases stack <;> rfl
  rw [e] at h
  exact unwind_good (s := s) (hT := hT) (ff := ff) (runtime := runtime) process exc stack ⟨⟨0, 0⟩, fun _ => none, [], none⟩
    ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩ gs h

theorem returnInto_good (process : Process World) (values : List FullVal) (stack : List Continuation)
    (gs : ∀ c ∈ stack, GoodCont s hT ff runtime c) {tr : Trace} {st' : State World}
    (h : returnInto process values stack = .next tr st' ∨ returnInto process values stack = .blocked tr st') :
    Good s hT ff runtime st' ∧ ¬ Bad s hT ff runtime st'.frame.point := by
  cases stack with
  | nil =>
    simp only [returnInto] at h
    split at h <;> simp at h
  | cons c rest =>
    simp only [returnInto] at h
    split at h
    · simp only [TracedStep.next.injEq, reduceCtorEq, or_false] at h
      obtain ⟨-, rfl⟩ := h
      have gc := gs c (by simp)
      exact ⟨⟨gc.1, fun x hx => gs x (by simp [hx])⟩, gc.2.1⟩
    · simp at h

theorem pre_cases {α : Type} {tr : Trace} {x : TracedStep α} {tr' : Trace} {st' : α}
    (h : pre tr x = .next tr' st' ∨ pre tr x = .blocked tr' st') :
    ∃ t, x = .next t st' ∨ x = .blocked t st' := by
  cases x with
  | next t s0 =>
    refine ⟨t, .inl ?_⟩
    cases tr <;> rcases h with h | h <;> simp_all [pre, TracedStep.prepend]
  | blocked t s0 =>
    refine ⟨t, .inr ?_⟩
    cases tr <;> rcases h with h | h <;> simp_all [pre, TracedStep.prepend]
  | done t fin => cases tr <;> rcases h with h | h <;> simp_all [pre, TracedStep.prepend]
  | stuck => cases tr <;> rcases h with h | h <;> simp_all [pre, TracedStep.prepend]

section
variable (hverify : ssa.verify.verify_code f = ok 0#u8)

include s hverify hU in
/-- Inside the placement, a row of `U` writes no fresh slot. -/
theorem writes_clean {m pc : Nat} {row : FullSsa.Block} (read : (UU.blocks m)[pc]? = some row)
    {d : Nat} (hdw : d ∈ allWrites row) (hin : In p sl u ⟨m, pc⟩) : ¬ F f g d := by
  intro hF
  obtain ⟨h, c, code, -, hm, placed, link, -, lo, atOffset⟩ := programExt_pc_origin hU read
  have placedM : (h, c) ∈ moduleLayout (replaceFunction p sl u) m := by
    have := placed; unfold ModuleFunctionAt at this; rw [hm] at this; exact this
  have within : pc - c < code.compiled.size := (Array.getElem?_eq_some_iff.mp atOffset).1
  have endH := Rows.size_end code.entryRead code.lowered
  have hh := ((RowOkExt.in_range_iff hU placedM lo (by rw [endH]; omega)).mp hin).1
  subst hh
  have facts := functionExt_facts code.entryRead code.lowered atOffset
  obtain ⟨v, hv, rfl⟩ := facts.1 d hdw
  have := Reads.slot_lt code.entry.params.val (RowOkExt.u_defs_lt s hverify v hv)
  have := RowOkExt.fresh_above s hverify code.entryRead hF
  omega
end

include s hU in
theorem entries_good (extNone : ∀ n a pc, external u.mod_atom.val n a = .function pc → False) :
    Entries (fun pt => ¬ Bad s hT ff runtime pt) UU where
  exports := by
    intro m n a pc found
    have tables := programWith_tables (member := extMember) hU
    rw [tables.2.2] at found
    dsimp only at found
    split at found
    · cases hf : findEntry (moduleLayout (replaceFunction p sl u) m) _ with
      | none => rw [hf] at found; cases found
      | some q =>
        rw [hf] at found
        simp only [Option.map_some, Option.getD_some, Export.function.injEq] at found
        subst found
        obtain ⟨⟨k, b⟩, mem, rfl⟩ := findEntry_mem hf
        exact base_safe hU mem
    · rintro ⟨c, hc, im, -, -⟩
      obtain ⟨-, -, -, -, -, -, hm, -, -⟩ := chain_shape hc
      simp only at im
      have hmu : m = u.mod_atom.val := by rw [s.sameLayout.mod, im, hm]
      rw [hmu] at found
      exact extNone _ _ _ found
  funs := by
    intro m i e found
    have tables := programWith_tables (member := extMember) hU
    rw [tables.2.1] at found
    exact entryPoint_safe hU (funs_point_with found)

section
variable (nh : ChainsExt.NoHandlerFail s) (hverify : ssa.verify.verify_code f = ok 0#u8)
  (extNone : ∀ n a pc, external u.mod_atom.val n a = .function pc → False)

/-- Where a step lands: outside every chain interior, or at the same point or the next row. -/
def Landed (st st' : State World) : Prop :=
  ¬ Bad s hT ff runtime st'.frame.point ∨
    (st'.frame.point.modAtom = st.frame.point.modAtom ∧
      (st'.frame.point.pc = st.frame.point.pc ∨ st'.frame.point.pc = st.frame.point.pc + 1))

include nh hverify extNone hU in
/-- **A step of `U` keeps the invariant**, and lands outside every chain interior or at the same
point or the next row. -/
theorem step_good {st st' : State World} {tr : Trace} (good : Good s hT ff runtime st)
    (hs : FullSsa.step runtime UU st = .next tr st' ∨ FullSsa.step runtime UU st = .blocked tr st') :
    Good s hT ff runtime st' ∧ Landed (s := s) (hT := hT) (ff := ff) (runtime := runtime) st st' := by
  rw [step_eq_resume] at hs
  cases read : (UU.blocks st.frame.point.modAtom)[st.frame.point.pc]? with
  | none =>
    simp only [frameStep, read, FrameOut.resume] at hs
    simp at hs
  | some row =>
    obtain ⟨h, base, own, tgts, calls⟩ := row_shape hU read
    have hx : frameStep runtime UU st.frame st.process = fExec runtime UU (bare st.frame st.process) row := by
      simp only [frameStep, read]
    have pw := pushW_exec runtime UU (bare st.frame st.process) row
    rw [← hx] at pw
    -- the landing of an outcome handed to the callers
    have tgtOwn : ∀ {x}, Tgt s hT ff runtime st.frame.point.modAtom st.frame.point.pc x →
        Own (replaceFunction p sl u) st.frame.point.modAtom x (h, base) := by
      intro x hx
      obtain ⟨⟨hb, o1, o2⟩, -⟩ := hx
      rw [own_unique o1 own] at o2; exact o2
    have local_ok : ∀ {tr0 : Trace} {fr : Frame} {pu : List Continuation} {π : Process World},
        (frameStep runtime UU st.frame st.process = .next tr0 fr pu π ∨
          frameStep runtime UU st.frame st.process = .blocked tr0 fr pu π) →
        Good s hT ff runtime ⟨fr, pu ++ st.stack, π⟩ ∧
          Landed (s := s) (hT := hT) (ff := ff) (runtime := runtime) st ⟨fr, pu ++ st.stack, π⟩ := by
      intro tr0 fr pu π hout
      have pwOut : ∀ c ∈ pu, ∀ d ∈ c.workerDsts.getD [c.dst], d ∈ allWrites row := by
        rcases hout with e | e <;> rw [e] at pw <;> exact pw
      by_cases isPrim : ∃ b, row = .prim b
      · obtain ⟨b, rfl⟩ := isPrim
        have po := primOk runtime (bare st.frame st.process) b
        rw [← show fExec runtime UU (bare st.frame st.process) (.prim b) = fExecPrim runtime _ b from rfl,
          ← hx] at po
        have po' : PrimOk st.frame b (.next tr0 fr pu π) := by
          rcases hout with e | e <;> rw [e] at po
          · exact po
          · simp only [PrimOk] at po ⊢; exact po
        simp only [PrimOk] at po'
        obtain ⟨rfl, fm, fpc, fh, fc⟩ := po'
        have ownX : Own (replaceFunction p sl u) st.frame.point.modAtom fr.point.pc (h, base) := by
          rcases fpc with e | e | ⟨hd, mem, e⟩
          · exact (tgts _ (by rw [e]; simp [localTargets])).1
          · exact (tgts _ (List.mem_cons_of_mem _ e)).1
          · rw [e]; exact tgtOwn (good.1.1 hd mem)
        have toX : ∀ {t}, Tgt s hT ff runtime st.frame.point.modAtom st.frame.point.pc t →
            Tgt s hT ff runtime fr.point.modAtom fr.point.pc t := by
          intro t ht
          rw [fm]
          exact tgt_shift ht ⟨(h, base), own, ownX⟩
        refine ⟨⟨⟨fun hd mem => toX (good.1.1 hd (fh hd mem)), fun hd e hc => ?_⟩, ?_⟩, ?_⟩
        · rcases fc hd e hc with mem | ⟨e', hc'⟩
          · exact toX (good.1.1 hd mem)
          · exact toX (good.1.2 hd e' hc')
        · intro c hc; exact good.2 c (by simpa using hc)
        · rcases fpc with e | e | ⟨hd, mem, e⟩
          · exact .inr ⟨fm, .inr e⟩
          · rcases (tgts _ (List.mem_cons_of_mem _ e)).2 with e' | bs
            · exact .inr ⟨fm, .inr e'⟩
            · left
              have := blockStart_safe (s := s) (hT := hT) (ff := ff) (runtime := runtime) own.1 bs
              intro bad; apply this
              have pe : fr.point = ⟨st.frame.point.modAtom, fr.point.pc⟩ := by rw [← fm]
              rw [pe] at bad; exact bad
          · left
            have := (good.1.1 hd mem).2
            intro bad; apply this
            have pe : fr.point = ⟨st.frame.point.modAtom, hd.target⟩ := by rw [← fm, ← e]
            rw [pe] at bad; exact bad
      · have np : ∀ b, row ≠ .prim b := fun b e => isPrim ⟨b, e⟩
        have notBadPc : ∀ {x}, Bad s hT ff runtime ⟨st.frame.point.modAtom, x⟩ →
            x ≠ st.frame.point.pc ∧ x ≠ st.frame.point.pc + 1 := by
          intro x bad
          obtain ⟨⟨b1, r1⟩, -, ⟨b0, r0⟩⟩ := bad_rows hU nh bad
          constructor
          · rintro rfl; rw [read] at r1; exact np b1 (Option.some.inj r1)
          · rintro rfl; simp only [Nat.add_sub_cancel] at r0; rw [read] at r0; exact np b0 (Option.some.inj r0)
        let P : Nat → Prop := fun x => Own (replaceFunction p sl u) st.frame.point.modAtom x (h, base) ∧
          ¬ Bad s hT ff runtime ⟨st.frame.point.modAtom, x⟩
        have hpc : P st.frame.point.pc := ⟨own, fun bad => (notBadPc bad).1 rfl⟩
        have tgtP : ∀ {x}, Tgt s hT ff runtime st.frame.point.modAtom st.frame.point.pc x → P x :=
          fun hx => ⟨tgtOwn hx, hx.2⟩
        have fin : FrameIn P st.frame :=
          ⟨fun hd mem => tgtP (good.1.1 hd mem), fun hd e hc => tgtP (good.1.2 hd e hc)⟩
        have hT' : ∀ x ∈ localTargets st.frame.point.pc row, P x := by
          intro x hx
          obtain ⟨o, sh⟩ := tgts x hx
          refine ⟨o, ?_⟩
          rcases sh with rfl | bs
          · exact fun bad => (notBadPc bad).2 rfl
          · exact blockStart_safe own.1 bs
        have hC : ∀ x ∈ callTargets row,
            (fun pt => ¬ Bad s hT ff runtime pt) ⟨st.frame.point.modAtom, x⟩ :=
          fun x hx => entryPoint_safe hU (calleeEntry_point (calls x hx))
        have lands := frameStep_lands (frame := st.frame) (process := st.process) runtime
          (entries_good (s := s) (hT := hT) (ff := ff) (runtime := runtime) hU extNone) read hpc fin hT' hC
        have toTgt : ∀ {fr : Frame} {x}, fr.point.modAtom = st.frame.point.modAtom → P fr.point.pc → P x →
            Tgt s hT ff runtime fr.point.modAtom fr.point.pc x := by
          intro fr x fm pf px
          rw [fm]; exact ⟨⟨(h, base), pf.1, px.1⟩, px.2⟩
        have landsOut : Lands P st.frame.point.modAtom (fun pt => ¬ Bad s hT ff runtime pt)
            (.next tr0 fr pu π) := by
          rcases hout with e | e <;> rw [e] at lands
          · exact lands
          · simpa only [Lands] using lands
        simp only [Lands] at landsOut
        rcases landsOut with ⟨rfl, fm, fpc, ffin⟩ | ⟨hh, hc, cpt, conts⟩
        · refine ⟨⟨⟨fun hd mem => toTgt fm fpc (ffin.1 hd mem),
            fun hd e hc => toTgt fm fpc (ffin.2 hd e hc)⟩, fun c hc => good.2 c (by simpa using hc)⟩, .inl ?_⟩
          have pe : fr.point = ⟨st.frame.point.modAtom, fr.point.pc⟩ := by rw [← fm]
          show ¬ Bad s hT ff runtime fr.point
          rw [pe]; exact fpc.2
        · refine ⟨⟨⟨fun hd mem => (by rw [hh] at mem; cases mem), fun hd e h' => (by rw [hc] at h'; cases h')⟩, ?_⟩,
            .inl cpt⟩
          intro c mem
          rcases List.mem_append.mp mem with mem | mem
          · obtain ⟨⟨cm, cpc, cfin⟩, ch⟩ := conts c mem
            refine ⟨⟨fun hd m' => toTgt cm cpc (cfin.1 hd m'), fun hd e h' => toTgt cm cpc (cfin.2 hd e h')⟩,
              ?_, fun hd h' => toTgt cm cpc (ch hd h'), ?_⟩
            · have pe : c.frame.point = ⟨st.frame.point.modAtom, c.frame.point.pc⟩ := by rw [← cm]
              rw [pe]; exact cpc.2
            · rintro d hd ⟨hin, hF⟩
              have same := same_of_sameFn hU ⟨(h, base), own, cpc.1⟩
              have pe : c.frame.point = ⟨st.frame.point.modAtom, c.frame.point.pc⟩ := by rw [← cm]
              rw [pe] at hin
              exact writes_clean (s := s) hU hverify read (pwOut c mem d hd) (same.mpr hin) hF
          · exact good.2 c mem
    generalize hout : frameStep runtime UU st.frame st.process = out at hs local_ok
    cases out with
    | next tr0 fr pu π =>
      simp only [FrameOut.resume] at hs
      rcases hs with hs | hs <;> simp only [TracedStep.next.injEq, reduceCtorEq] at hs
      obtain ⟨-, rfl⟩ := hs
      exact local_ok (.inl rfl)
    | blocked tr0 fr pu π =>
      simp only [FrameOut.resume] at hs
      rcases hs with hs | hs <;> simp only [TracedStep.blocked.injEq, reduceCtorEq] at hs
      obtain ⟨-, rfl⟩ := hs
      exact local_ok (.inr rfl)
    | ret tr0 vals π =>
      simp only [FrameOut.resume] at hs
      obtain ⟨t, ht⟩ := pre_cases hs
      have := returnInto_good π vals st.stack good.2 ht
      exact ⟨this.1, .inl this.2⟩
    | raise tr0 exc π =>
      simp only [FrameOut.resume] at hs
      obtain ⟨t, ht⟩ := pre_cases hs
      have := unwindCallers_good π exc st.stack good.2 ht
      exact ⟨this.1, .inl this.2⟩
    | final tr0 fin => simp [FrameOut.resume] at hs
    | stuck => simp [FrameOut.resume] at hs

include nh hverify extNone hU in
/-- **Every reachable state of `U` is `Good`.** -/
theorem reach_good {st : State World} (hr : StartReachable runtime UU st) : Good s hT ff runtime st := by
  induction hr with
  | start =>
    exact ⟨⟨fun _ h => (by simp [State.initial] at h), fun _ _ h => (by simp [State.initial] at h)⟩,
      fun _ h => (by simp [State.initial] at h)⟩
  | next _ hs ih => exact (step_good hU nh hverify extNone ih (.inl hs)).1
  | blocked _ hs ih => exact (step_good hU nh hverify extNone ih (.inr hs)).1

include hT ff nh hverify extNone hU in
/-- **`SplitCodeExt.inv`.** -/
theorem inv_ok : ∀ st, StartReachable runtime UU st → Scrub.Inv (In := In p sl u) (F := F f g) st := by
  intro st hr
  have gd := reach_good (hT := hT) (ff := ff) hU nh hverify extNone hr
  refine ⟨fun hd mem => same_of_sameFn hU (gd.1.1 hd mem).1, fun c hc => ?_⟩
  have gc := gd.2 c hc
  exact ⟨fun hd mem => same_of_sameFn hU (gc.1.1 hd mem).1,
    fun hd h' => same_of_sameFn hU (gc.2.2.1 hd h').1, gc.2.2.2⟩

include nh hverify extNone hU in
/-- **`SplitCodeExt.landOk`.** -/
theorem landOk_ok : ∀ st, StartReachable runtime UU st → ∀ (pr : Process World) e tr st',
    ({ st with process := pr } : State World).raise e = .next tr st' →
    ∀ c, ChainsExt.chainsOf s hT ff runtime c → ¬ c.Interior st'.frame.point := by
  intro st hr pr e tr st' h c hc hint
  have gd := reach_good (hT := hT) (ff := ff) hU nh hverify extNone hr
  exact (unwind_good pr e st.stack st.frame gd.1 gd.2 (.inl h)).2 ⟨c, hc, hint⟩

include nh hverify extNone hU in
/-- **`SplitCodeExt.entry`.** -/
theorem entry_ok : ∀ st st' tr, StartReachable runtime UU st →
    (FullSsa.step runtime UU st = .next tr st' ∨ FullSsa.step runtime UU st = .blocked tr st') →
    ∀ c, ChainsExt.chainsOf s hT ff runtime c → c.Interior st'.frame.point → c.InRange st.frame.point := by
  intro st st' tr hr hs c hc hint
  have gd := reach_good (hT := hT) (ff := ff) hU nh hverify extNone hr
  rcases (step_good hU nh hverify extNone gd hs).2 with nb | ⟨hm, hpc⟩
  · exact absurd ⟨c, hc, hint⟩ nb
  · obtain ⟨im, lo, hi⟩ := hint
    refine ⟨by rw [← hm]; exact im, ?_, ?_⟩ <;> rcases hpc with e | e <;> rw [e] at lo hi <;> omega

include nh hverify extNone hU in
/-- **Every `StartReachableCut` state of `U` is `Good`** (`drainState` only touches `world`/`mailbox`). -/
theorem reach_good_cut {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {st : State World} (hr : StepExt.StartReachableCut runtime commutes drainPrefix UU st) :
    Good s hT ff runtime st := by
  induction hr with
  | start =>
    exact ⟨⟨fun _ h => (by simp [State.initial] at h), fun _ _ h => (by simp [State.initial] at h)⟩,
      fun _ h => (by simp [State.initial] at h)⟩
  | next _ hs ih => exact (step_good hU nh hverify extNone ih (.inl hs)).1
  | blocked _ hs ih => exact (step_good hU nh hverify extNone ih (.inr hs)).1
  | drain _ _ ih => exact ih

include hT ff nh hverify extNone hU in
/-- **`inv_ok` for `StartReachableCut`.** -/
theorem inv_ok_cut {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop} :
    ∀ st, StepExt.StartReachableCut runtime commutes drainPrefix UU st →
      Scrub.Inv (In := In p sl u) (F := F f g) st := by
  intro st hr
  have gd := reach_good_cut (hT := hT) (ff := ff) hU nh hverify extNone hr
  refine ⟨fun hd mem => same_of_sameFn hU (gd.1.1 hd mem).1, fun c hc => ?_⟩
  have gc := gd.2 c hc
  exact ⟨fun hd mem => same_of_sameFn hU (gc.1.1 hd mem).1,
    fun hd h' => same_of_sameFn hU (gc.2.2.1 hd h').1, gc.2.2.2⟩

include nh hverify extNone hU in
/-- **`landOk_ok` for `StartReachableCut`.** -/
theorem landOk_ok_cut {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop} :
    ∀ st, StepExt.StartReachableCut runtime commutes drainPrefix UU st →
      ∀ (pr : Process World) e tr st',
      ({ st with process := pr } : State World).raise e = .next tr st' →
      ∀ c, ChainsExt.chainsOf s hT ff runtime c → ¬ c.Interior st'.frame.point := by
  intro st hr pr e tr st' h c hc hint
  have gd := reach_good_cut (hT := hT) (ff := ff) hU nh hverify extNone hr
  exact (unwind_good pr e st.stack st.frame gd.1 gd.2 (.inl h)).2 ⟨c, hc, hint⟩

include nh hverify extNone hU in
/-- **`entry_ok` for `StartReachableCut`.** -/
theorem entry_ok_cut {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop} :
    ∀ st st' tr, StepExt.StartReachableCut runtime commutes drainPrefix UU st →
      (FullSsa.step runtime UU st = .next tr st' ∨ FullSsa.step runtime UU st = .blocked tr st') →
      ∀ c, ChainsExt.chainsOf s hT ff runtime c → c.Interior st'.frame.point → c.InRange st.frame.point := by
  intro st st' tr hr hs c hc hint
  have gd := reach_good_cut (hT := hT) (ff := ff) hU nh hverify extNone hr
  rcases (step_good hU nh hverify extNone gd hs).2 with nb | ⟨hm, hpc⟩
  · exact absurd ⟨c, hc, hint⟩ nb
  · obtain ⟨im, lo, hi⟩ := hint
    refine ⟨by rw [← hm]; exact im, ?_, ?_⟩ <;> rcases hpc with e | e <;> rw [e] at lo hi <;> omega

end

end Reach

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.ReachExt

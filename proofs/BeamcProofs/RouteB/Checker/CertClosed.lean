import BeamcProofs.RouteB.Checker.CertPlacement
import BeamcProofs.RouteB.Checker.CertRows
import BeamcProofs.Refine.FunRefl
import BeamcProofs.RouteB.Checker.CertOpt

/-!
# `CERT-OPT`: an unchanged function's steps stay in it (LV, 12-12)

The rows of a `programExt` function target its own interval and call link entries
(`CertRows`); a frame step goes only to its row's targets, its held handlers or a callee entry
(`FrameTargets.frameStep_lands`). This file puts the two together in program coordinates.
-/

namespace BeamcProofs.RouteB.Checker.Placement

open Aeneas Aeneas.Std
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.FullPassSound (PcLayout SameFunctionHeader)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programExt programExt_pc_origin
  functionExt_position terminator_before_end programLink InFunc BlockStart CalleeEntry
  instrExt_row termBlockExt_row resumeAt resumeEdge_in_func)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (moduleLayout findEntry placeFunctions)
open BeamcProofs.Refine.FrameTargets (localTargets callTargets)

/-- **The targets of a source row**, in program coordinates: every row of `programExt` lies in
the interval of a placed function, its static targets stay in that interval, and its local calls
go to link entries of the module. -/
theorem source_row_targets {input : ssa.SsaProgram} {external : Exports} {source : FullSsa.Program}
    (before : programExt (funIndex := none) input external = some source) {m p : Nat} {row : FullSsa.Block}
    (read : (source.blocks m)[p]? = some row) :
    ∃ g base, (g, base) ∈ moduleLayout input m ∧ base ≤ p ∧ p < fend (g, base) ∧
      (∀ t ∈ localTargets p row, base ≤ t ∧ t < fend (g, base)) ∧
      ∀ t ∈ callTargets row, CalleeEntry (programLink (funIndex := none) input) m t := by
  obtain ⟨g, base, old, -, moduleEq, location, oldLink, -, low, cell⟩ :=
    programExt_pc_origin before read
  subst moduleEq
  obtain ⟨n, b, index, rowAt, atPc, origin⟩ :=
    functionExt_position old.entryRead old.lowered (offset := p - base) cell
  have ends := terminator_before_end (base := base) rowAt
  have startIn : ∀ t, BlockStart g base t → base ≤ t ∧ t < fend (g, base) := by
    rintro t ⟨b', blk, hb, rfl⟩
    have := terminator_before_end (base := base) hb
    rw [blockPc_add_base] at this ⊢
    unfold fend; dsimp only
    rw [blockPc_add_base]
    omega
  refine ⟨g, base, location, low, ?_, ?_⟩
  · unfold fend; dsimp only
    rcases origin with ⟨i, instrAt, -⟩ | ⟨last, -⟩
    · have := (List.getElem?_eq_some_iff.mp instrAt).1
      omega
    · omega
  rcases origin with ⟨i, instrAt, translated⟩ | ⟨last, translated⟩
  · have inside := (List.getElem?_eq_some_iff.mp instrAt).1
    have resumeIn : ∀ r, resumeAt g base old.entry.params.val b index = some r →
        BlockStart g base r.target := by
      intro r hr
      unfold resumeAt at hr
      split at hr
      · obtain ⟨b', blk, hb, hpc⟩ := resumeEdge_in_func hr
        exact ⟨b', blk, hb, hpc⟩
      · cases hr
    obtain ⟨locals, calls⟩ := instrExt_row (pc := p) resumeIn translated
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rcases locals t ht with rfl | start
      · unfold fend; dsimp only; omega
      · exact startIn t start
    · rw [← oldLink]; exact calls t ht
  · have pcEq : base + (p - base) = p := by omega
    rw [pcEq] at translated
    obtain ⟨locals, calls⟩ := termBlockExt_row translated
    refine ⟨fun t ht => startIn t (locals t ht), fun t ht => ?_⟩
    rw [← oldLink]; exact calls t ht

/-! ## Callee entries -/

open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (captureCounts)

/-- A point a call may enter: the entry of a function of its module, or any point of a module
with no function of the program (an external export). -/
def EntryPoint (input : ssa.SsaProgram) (pt : Point) : Prop :=
  (∃ x ∈ moduleLayout input pt.modAtom, x.2 = pt.pc) ∨ moduleLayout input pt.modAtom = []

theorem findEntry_mem {l : List (ssa.SsaFunction × Nat)} {id : ssa.FuncId} {pc : Nat}
    (h : findEntry l id = some pc) : ∃ x ∈ l, x.2 = pc := by
  change l.findSome? (fun (f, base) => if f.id.val = id.val then some base else none) = some pc at h
  obtain ⟨⟨f, base⟩, mem, hx⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hx
  split at hx
  · cases hx; exact ⟨_, mem, rfl⟩
  · cases hx

theorem calleeEntry_point {input : ssa.SsaProgram} {m t : Nat}
    (h : CalleeEntry (programLink (funIndex := none) input) m t) : EntryPoint input ⟨m, t⟩ := by
  obtain ⟨cid, g, found, rfl⟩ := h
  change (do
    let f ← input.functions.val[cid.val]?
    if f.id.val ≠ cid.val then none else
    let pc ← findEntry (moduleLayout input f.mod_atom.val) cid
    return (f, pc)) = some (g, t) at found
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨f, -, found⟩ := found
  split at found
  · cases found
  · obtain ⟨pc, hpc, found⟩ := Option.bind_eq_some_iff.mp found
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨rfl, rfl⟩ := found
    exact .inl (findEntry_mem hpc)

theorem funs_point {input : ssa.SsaProgram} {m index : Nat} {e : LocalFunEntry}
    (h : (programLink (funIndex := none) input).funs m index = some e) : EntryPoint input ⟨m, e.pc⟩ := by
  -- Without the FunT index table the reference closure table is empty (fail-closed, `FUNINDEX-TOP`).
  cases (show (none : Option LocalFunEntry) = some e from h)

open private closureEntries from BeamcProofs.Opt.Extracted.CoreToFullSsa in
/-- `funs_point` with the FunT index table: a closure entry is a function's entry pc. -/
theorem funs_point_with {input : ssa.SsaProgram}
    {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {m index : Nat}
    {e : LocalFunEntry} (h : (programLink input funIndex).funs m index = some e) :
    EntryPoint input ⟨m, e.pc⟩ := by
  cases funIndex with
  | none => exact funs_point h
  | some table =>
    change closureEntries input (some table) m index = some e at h
    unfold closureEntries at h
    dsimp only at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨f, -, h⟩ := h
    split at h
    · cases h
    · obtain ⟨⟨a, n⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · obtain ⟨pc, hpc, h⟩ := Option.bind_eq_some_iff.mp h
          simp only [Option.pure_def, Option.some.injEq] at h
          subst h
          exact .inl (findEntry_mem hpc)

/-- **The entries of a lowered program are entry points**, given that external exports name only
modules with no function of the program. -/
theorem entries_points {input : ssa.SsaProgram} {external : Exports} {source : FullSsa.Program}
    (before : programExt (funIndex := none) input external = some source)
    (externalOut : ∀ m n a pc, external m n a = .function pc → moduleLayout input m = []) :
    BeamcProofs.Refine.FrameTargets.Entries (EntryPoint input) source where
  exports := by
    intro m n a pc found
    have tables := BeamcProofs.Opt.Extracted.CoreToFullSsa.programWith_tables
      (member := BeamcProofs.Opt.Extracted.CoreToFullSsa.extMember) before
    rw [tables.2.2] at found
    dsimp only at found
    split at found
    · cases hf : findEntry (moduleLayout input m) _ with
      | none => rw [hf] at found; cases found
      | some q =>
        rw [hf] at found
        simp only [Option.map_some, Option.getD_some, Export.function.injEq] at found
        subst found
        exact .inl (findEntry_mem hf)
    · exact .inr (externalOut _ _ _ _ found)
  funs := by
    intro m index e found
    have tables := BeamcProofs.Opt.Extracted.CoreToFullSsa.programWith_tables
      (member := BeamcProofs.Opt.Extracted.CoreToFullSsa.extMember) before
    rw [tables.2.1] at found
    exact funs_point found

/-! ## `closed` -/

open BeamcProofs.Refine.FrameLift (Owned ContOwned catchIn)
open BeamcProofs.Refine.FrameTargets (Lands LocalAt ContIn FrameIn frameStep_lands)
open BeamcProofs.Spec.FullSsa.Frame (frameStep FrameOut)

/-- A callee entry of a certified optimization: the relocated entry frame of a function, with no
handlers. -/
def CertEntry (input optimized : ssa.SsaProgram) (fg ff : Frame) : Prop :=
  fg = (certLayout input optimized).frame ff ∧ ff.handlers = [] ∧ ff.caught = none ∧
    EntryPoint input ff.point

theorem placed_pair {input optimized : ssa.SsaProgram}
    (paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val)
    {m : Nat} {x : ssa.SsaFunction × Nat} (placed : x ∈ moduleLayout input m) :
    ∃ y, PlacedPair input optimized m x y ∧ SameFunctionHeader x.1 y.1 := by
  have pl := place_forall₂ (filter_forall₂ paired m) 0 0
  exact forall₂_zip pl placed

variable {World : Type}

/-- **`RelocParts.closed` for a certified optimization**: a step from a frame the map assigns to
function `i` (its point and every handler it holds) stays in `i`, or enters a callee with no
handlers after saving callers that stay in `i`. -/
theorem cert_closed {input optimized : ssa.SsaProgram} {external : Exports}
    {source : FullSsa.Program} (runtime : Runtime World)
    (paired : List.Forall₂ SameFunctionHeader input.functions.val optimized.functions.val)
    (nonempty' : ∀ g ∈ optimized.functions.val, 0 < g.blocks.val.length) (ids : CertIds input)
    (before : programExt (funIndex := none) input external = some source)
    (externalOut : ∀ m n a pc, external m n a = .function pc → moduleLayout input m = [])
    (i : Nat) {frame : Frame} {process : Process World} {tr : Trace} {frame' : Frame}
    {pushed : List Continuation} {process' : Process World}
    (own : Owned (certLayout input optimized) (certOwner input optimized) i frame)
    (step : frameStep runtime source frame process = .next tr frame' pushed process' ∨
      frameStep runtime source frame process = .blocked tr frame' pushed process') :
    ((pushed = [] ∧ Owned (certLayout input optimized) (certOwner input optimized) i frame') ∨
        CertEntry input optimized ((certLayout input optimized).frame frame') frame') ∧
      ∀ c ∈ pushed, ContOwned (certLayout input optimized) (certOwner input optimized) i c := by
  cases hr : (source.blocks frame.point.modAtom)[frame.point.pc]? with
  | none =>
    exfalso
    unfold frameStep at step
    rw [hr] at step
    rcases step with h | h <;> cases h
  | some row =>
    obtain ⟨g, base, placed, low, high, locals, calls⟩ := source_row_targets before hr
    obtain ⟨y, pair, header⟩ := placed_pair paired placed
    have atP := certOwner_inside paired nonempty' pair low high
    have ownP : certOwner input optimized
        ⟨frame.point.modAtom, certLayout input optimized frame.point.modAtom frame.point.pc⟩ = i :=
      own.1
    rw [atP] at ownP
    have idEq : y.1.id.val = g.id.val := congrArg (fun v => v.val) header.id
    have gId : g.id.val = i := by rw [← idEq]; exact ownP
    let m := frame.point.modAtom
    let P : Nat → Prop := fun t => base ≤ t ∧ t < fend (g, base)
    have ownerI : ∀ t, P t → certOwner input optimized ⟨m, certLayout input optimized m t⟩ = i := by
      intro t ht
      rw [certOwner_inside paired nonempty' pair ht.1 ht.2, idEq, gId]
    have inv : ∀ t, certOwner input optimized ⟨m, certLayout input optimized m t⟩ = i → P t := by
      intro t ht
      rw [← gId] at ht
      exact certOwner_inv paired nonempty' ids placed ht
    have fin : FrameIn P frame :=
      ⟨fun h hh => inv _ (own.2.1 h hh), fun h e hc => inv _ (own.2.2 h e hc)⟩
    have lands := frameStep_lands (P := P) (C := EntryPoint input) runtime
      (entries_points before externalOut) (process := process) hr ⟨low, high⟩ fin locals
      (fun t ht => calleeEntry_point (calls t ht))
    have ownedOf : ∀ fr, LocalAt P m fr →
        Owned (certLayout input optimized) (certOwner input optimized) i fr := by
      rintro fr ⟨mod, pc, hfin⟩
      refine ⟨?_, ?_, ?_⟩
      · show certOwner input optimized
          ⟨fr.point.modAtom, certLayout input optimized fr.point.modAtom fr.point.pc⟩ = i
        rw [mod]; exact ownerI _ pc
      · intro h hh
        show certOwner input optimized
          ⟨fr.point.modAtom, certLayout input optimized fr.point.modAtom h.target⟩ = i
        rw [mod]; exact ownerI _ (hfin.1 h hh)
      · intro h e hc
        show certOwner input optimized
          ⟨fr.point.modAtom, certLayout input optimized fr.point.modAtom h.target⟩ = i
        rw [mod]; exact ownerI _ (hfin.2 h e hc)
    have contOf : ∀ c, ContIn P m c →
        ContOwned (certLayout input optimized) (certOwner input optimized) i c := by
      rintro c ⟨loc, ch⟩
      refine ⟨ownedOf _ loc, ?_⟩
      intro exc fr hfr
      unfold catchIn at hfr
      split at hfr
      · rename_i h hh
        cases hfr
        refine ownedOf _ ⟨loc.1, ch h hh, loc.2.2.1, ?_⟩
        intro h' e he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact ch h hh
      · split at hfr
        · rename_i h rest hh
          cases hfr
          refine ownedOf _ ⟨loc.1, loc.2.2.1 h (by rw [hh]; exact List.mem_cons_self), ?_, ?_⟩
          · intro h' mem
            exact loc.2.2.1 h' (by rw [hh]; exact List.mem_cons_of_mem _ mem)
          · intro h' e he
            simp only [Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, -⟩ := he
            exact loc.2.2.1 h (by rw [hh]; exact List.mem_cons_self)
        · cases hfr
    rcases step with h | h <;> rw [h] at lands
    · rcases lands with ⟨rfl, loc⟩ | ⟨hs, hc, pt, conts⟩
      · exact ⟨.inl ⟨rfl, ownedOf _ loc⟩, fun _ h => by cases h⟩
      · exact ⟨.inr ⟨rfl, hs, hc, pt⟩, fun c hc' => contOf c (conts c hc')⟩
    · rcases lands with ⟨rfl, loc⟩ | ⟨hs, hc, pt, conts⟩
      · exact ⟨.inl ⟨rfl, ownedOf _ loc⟩, fun _ h => by cases h⟩
      · exact ⟨.inr ⟨rfl, hs, hc, pt⟩, fun c hc' => contOf c (conts c hc')⟩

/-! ## `rows` and `checked` -/

open BeamcProofs.Opt.FullPassSound (rewriteBlock)
open BeamcProofs.Opt.Extracted.RelocatedCodeRegion (RowLayout)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt_function_code extMember_sized)

/-- Function `i` is not rewritten: every placed function with id `i` is its own counterpart. -/
def Unchanged (input optimized : ssa.SsaProgram) (i : Nat) : Prop :=
  ∀ m x y, PlacedPair input optimized m x y → x.1.id.val = i → y.1 = x.1

/-- Every PC in a placed function's interval has a row. -/
theorem row_exists {input : ssa.SsaProgram} {external : Exports} {source : FullSsa.Program}
    (before : programExt (funIndex := none) input external = some source) {m : Nat} {g : ssa.SsaFunction}
    {base p : Nat} (placed : (g, base) ∈ moduleLayout input m) (low : base ≤ p)
    (high : p < fend (g, base)) : ∃ row, (source.blocks m)[p]? = some row := by
  obtain ⟨inProgram, moduleEq⟩ := placed_member' placed
  dsimp only at inProgram moduleEq
  subst moduleEq
  obtain ⟨code, link, names⟩ := programExt_function_code before inProgram placed
  have sized := extMember_sized input (programLink (funIndex := none) input) g base code.compiled (by
    have run := code.lowered
    rw [link, names] at run
    exact run)
  unfold fend at high
  dsimp only at high
  have inside : p - base < code.compiled.size := by omega
  have read := code.codeRead (p - base) inside
  rw [show base + (p - base) = p by omega] at read
  rw [read]
  exact ⟨_, Array.getElem?_eq_getElem inside⟩

theorem paired_mem_rev {l l' : List ssa.SsaFunction} (paired : List.Forall₂ SameFunctionHeader l l') :
    ∀ {g'}, g' ∈ l' → ∃ g ∈ l, SameFunctionHeader g g' := by
  induction paired with
  | nil => intro g' h; cases h
  | cons head _ ih =>
    intro g' h
    rcases List.mem_cons.mp h with rfl | later
    · exact ⟨_, List.mem_cons_self, head⟩
    · obtain ⟨g, mem, hd⟩ := ih later
      exact ⟨g, List.mem_cons_of_mem _ mem, hd⟩

/-- **`RelocParts.rows` for a certified optimization.** -/
theorem cert_rows {input optimized : ssa.SsaProgram} (parts : CertParts input optimized)
    (nonempty' : ∀ g ∈ optimized.functions.val, 0 < g.blocks.val.length) (ids : CertIds input)
    {external external' : Exports} {source target : FullSsa.Program}
    (before : programExt (funIndex := none) input external = some source)
    (after : programExt (funIndex := none) optimized external' = some target) {i : Nat}
    (same : Unchanged input optimized i) {frame : Frame}
    (own : Owned (certLayout input optimized) (certOwner input optimized) i frame) :
    (target.blocks frame.point.modAtom)[certLayout input optimized frame.point.modAtom frame.point.pc]? =
      ((source.blocks frame.point.modAtom)[frame.point.pc]?).map
        (rewriteBlock (certLayout input optimized frame.point.modAtom) id) := by
  have ownP : certOwner input optimized
      ⟨frame.point.modAtom, certLayout input optimized frame.point.modAtom frame.point.pc⟩ = i :=
    own.1
  cases hr : (source.blocks frame.point.modAtom)[frame.point.pc]? with
  | some row =>
    rw [Option.map_some]
    apply parts.read before after hr
    intro g base placed low high
    obtain ⟨y, pair, header⟩ := placed_pair parts.paired placed
    have idEq : y.1.id.val = g.id.val := congrArg (fun v => v.val) header.id
    rw [certOwner_inside parts.paired nonempty' pair low high, idEq] at ownP
    have yg : y.1 = g := same _ _ _ pair ownP
    refine ⟨y.2, ?_⟩
    have : y = (g, y.2) := by rw [← yg]
    rw [this] at pair
    exact pair
  | none =>
    rw [Option.map_none]
    cases ht : (target.blocks frame.point.modAtom)[certLayout input optimized frame.point.modAtom
        frame.point.pc]? with
    | none => rfl
    | some trow =>
      exfalso
      obtain ⟨g', b', placed', low', high', -, -⟩ := source_row_targets after ht
      have ownQ : certOwner input optimized
          ⟨frame.point.modAtom, certLayout input optimized frame.point.modAtom frame.point.pc⟩ =
            g'.id.val := certOwner_at placed' low' high'
      rw [ownQ] at ownP
      rcases layout_cover input frame.point.modAtom frame.point.pc with ⟨x, mem, low, high⟩ | beyond
      · obtain ⟨row, hrow⟩ := row_exists before (g := x.1) (base := x.2) mem low high
        rw [hr] at hrow
        cases hrow
      · have atBeyond := certOwner_beyond parts.paired beyond
        rw [ownQ] at atBeyond
        obtain ⟨g, gIn, header⟩ := paired_mem_rev parts.paired (placed_member' placed').1
        have bound := ids.bounded g gIn
        have idEq : g'.id.val = g.id.val := congrArg (fun v => v.val) header.id
        rw [← parts.paired.length_eq] at atBeyond
        omega

/-- **`RelocParts.checked` for a certified optimization.** -/
theorem cert_checked {input optimized : ssa.SsaProgram} (parts : CertParts input optimized)
    (nonempty' : ∀ g ∈ optimized.functions.val, 0 < g.blocks.val.length)
    {external : Exports} {source : FullSsa.Program}
    (before : programExt (funIndex := none) input external = some source) {i : Nat}
    (same : Unchanged input optimized i) {frame : Frame} {row : FullSsa.Block}
    (own : Owned (certLayout input optimized) (certOwner input optimized) i frame)
    (read : (source.blocks frame.point.modAtom)[frame.point.pc]? = some row) :
    RowLayout (certLayout input optimized) frame.point row := by
  have ownP : certOwner input optimized
      ⟨frame.point.modAtom, certLayout input optimized frame.point.modAtom frame.point.pc⟩ = i :=
    own.1
  apply parts.checked before read
  intro g base placed low high
  obtain ⟨y, pair, header⟩ := placed_pair parts.paired placed
  have idEq : y.1.id.val = g.id.val := congrArg (fun v => v.val) header.id
  rw [certOwner_inside parts.paired nonempty' pair low high, idEq] at ownP
  have yg : y.1 = g := same _ _ _ pair ownP
  refine ⟨y.2, ?_⟩
  have : y = (g, y.2) := by rw [← yg]
  rw [this] at pair
  exact pair

/-- **The relocation facts of every unchanged function** (`RelocParts`), for a certified
optimization whose lowered programs are `source` and `target`. -/
theorem cert_relocParts {input optimized : ssa.SsaProgram} (parts : CertParts input optimized)
    (nonempty' : ∀ g ∈ optimized.functions.val, 0 < g.blocks.val.length) (ids : CertIds input)
    (runtime : Runtime World) {external external' : Exports} {source target : FullSsa.Program}
    (before : programExt (funIndex := none) input external = some source)
    (after : programExt (funIndex := none) optimized external' = some target)
    (externalOut : ∀ m n a pc, external m n a = .function pc → moduleLayout input m = [])
    {i : Nat} (same : Unchanged input optimized i) :
    BeamcProofs.RouteB.Checker.RelocParts runtime target source (certLayout input optimized)
      (certOwner input optimized) (CertEntry input optimized) i where
  rows frame own := cert_rows parts nonempty' ids before after same own
  checked frame row own read := cert_checked parts nonempty' before same own read
  closed own step := cert_closed runtime parts.paired nonempty' ids before externalOut _ own step

/-! ## Tables -/

theorem certLayout_empty {input optimized : ssa.SsaProgram} {m : Nat}
    (empty : moduleLayout input m = []) (pc : Nat) : certLayout input optimized m pc = pc := by
  unfold certLayout
  rw [show moduleLayout input m = [] from empty]
  simp [relocPc]

/-- **The tables of the lowered programs move with the map**: exports and closures relocate
their code addresses, the atom table is the same. -/
theorem cert_tables {input optimized : ssa.SsaProgram} (parts : CertParts input optimized)
    {external : Exports} {source target : FullSsa.Program}
    (before : programExt (funIndex := none) input external = some source)
    (after : programExt (funIndex := none) optimized external = some target)
    (externalOut : ∀ m n a pc, external m n a = .function pc → moduleLayout input m = []) :
    target.exports = (certLayout input optimized).exports source.exports ∧
      target.funs = (certLayout input optimized).closures source.funs ∧
      target.atomTable = source.atomTable := by
  have old := BeamcProofs.Opt.Extracted.CoreToFullSsa.programWith_tables
    (member := BeamcProofs.Opt.Extracted.CoreToFullSsa.extMember) before
  have new := BeamcProofs.Opt.Extracted.CoreToFullSsa.programWith_tables
    (member := BeamcProofs.Opt.Extracted.CoreToFullSsa.extMember) after
  refine ⟨?_, ?_, ?_⟩
  · rw [new.2.2, old.2.2]
    funext m n a
    unfold PcLayout.exports
    rw [parts.exportIds]
    cases found : (programLink (funIndex := none) input).exportId m n a with
    | some id =>
      simp only [found]
      rw [certLayout_findEntry parts.paired parts.nonempty m id]
      cases findEntry (moduleLayout input m) id <;> rfl
    | none =>
      simp only [found]
      cases ext : external m n a with
      | function pc =>
        simp only [ext]
        rw [certLayout_empty (externalOut _ _ _ _ ext)]
      | builtin => simp only [ext]
      | undefined => simp only [ext]
  · rw [new.2.1, old.2.1]
    exact parts.closures
  · rw [new.1, old.1, parts.shape]

end BeamcProofs.RouteB.Checker.Placement

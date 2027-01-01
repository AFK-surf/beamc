/-
L1 Ext port: **`split_wide_ops` is a resumable stage on `programExt`.**

`SplitCodeExt` from its fields (`splitCodeExt`) gives the hop `T ⊑ U` (`StepExt.splitHop`), so the
program with the split function `g` is a resumable stage of the program with the padded function
`u`. `u` differs from the original `f` only in heap checks (`Pad.padded_shape`), so `U ⊑ S` is
`erased_stage_ext .heap`.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideReachExt
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideSharedExt
import BeamcProofs.Sim.SsaToMach.LowerRtResumableExt
import BeamcProofs.Sim.SsaToMach.LowerRtStripWaitNext

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.StageExt

open Aeneas Aeneas.Std Result BeamcCore.Opt BeamcCore.LowerRt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open Outer Pad Rows3 Congr Twin Sites LinkCongr ProgramLevel Dispatch Step Chain Chains Code PointsExt

variable {p : ssa.SsaProgram} {sl : Usize} {f g u : ssa.SsaFunction}

section
variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (s : Setup p sl f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}
  (hT : programExt (replaceFunction p sl g) external funIndex = some TT)
  (hU : programExt (replaceFunction p sl u) external funIndex = some UU) (ff : FFacts f)
  (nh : ChainsExt.NoHandlerFail s) (hverify : ssa.verify.verify_code f = ok 0#u8)
  (hd : BeamcProofs.Ssa.HeaderOK f)
  (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds (replaceFunction p sl u))
  (exportArity : ∀ m n a id, (programLink (funIndex := none) (replaceFunction p sl u)).exportId m n a = some id →
      id.val = u.id.val → a = f.param_types.val.length)
  (extNone : ∀ n a pc, external u.mod_atom.val n a = .function pc → False)
  {World : Type} (runtime : Runtime World)

include s hT hU ff nh hverify hd ids exportArity extNone in
/-- **The split code** on `programExt`. -/
theorem splitCodeExt :
    StepExt.SplitCodeExt runtime TT UU (ChainsExt.chainsOf s hT ff runtime) (In p sl u) (F f g) where
  exports := CodeExt.exports_eq s.twinProgs hT hU
  funs := CodeExt.funs_eq s.twinProgs hT hU
  shared := fun m pc h => SharedExt.shared s hT hU ff m pc h
  tRow := fun _ hc => ChainsExt.chain_tRow s hT ff nh hc
  uRowAt := fun _ hc => ChainsExt.chain_uRow s hT hU ff nh hc
  disjoint := fun _ _ hc hc' => CodeExt.chains_disjoint s hT ff hc hc'
  contract := by
    intro c hc
    obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
    exact (Classical.choice (ChainsExt.site_chainOut s hT ff placed heb hb hs runtime)).contract
  rowsFail := by
    intro c hc
    obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
    exact (Classical.choice (ChainsExt.site_chainOut s hT ff placed heb hb hs runtime)).rowsFail
  failOk := fun c tg hc hf => SharedExt.fail_ok s hT ff c tg hc hf
  freshF := fun _ hc => PointsExt.freshF s hT ff hc
  chainIn := fun _ hc => PointsExt.chainIn s hT ff hc
  failIn := fun _ _ hc hf => PointsExt.failIn s hT ff hc hf
  landOk := ReachExt.landOk_ok (s := s) (hT := hT) (ff := ff) (runtime := runtime) hU nh hverify extNone
  wideClean := fun _ hc => PointsExt.wideClean s hT ff hc
  entry := ReachExt.entry_ok (s := s) (hT := hT) (ff := ff) (runtime := runtime) hU nh hverify extNone
  inv := ReachExt.inv_ok (s := s) (hT := hT) (ff := ff) (runtime := runtime) hU nh hverify extNone
  rowOk := fun st b _ read => RowOkExt.rowOk s hverify hd ids hU st b read
  ef := EntryFitExt.ef s hU hd exportArity extNone
  ff := EntryFitExt.ff s hU hd ids

include s hT hU in
theorem entry_eq (call : BeamcProofs.Opt.FullPassSound.ExportedCall) : call.entry TT = call.entry UU := by
  unfold BeamcProofs.Opt.FullPassSound.ExportedCall.entry
  rw [CodeExt.exports_eq s.twinProgs hT hU]

include hU extNone in
/-- The entry of a local fun of `U` lies in no chain interior. -/
theorem local_safe {m i : Nat} {e : FullMachine.LocalFunEntry} (found : UU.funs m i = some e) :
    ∀ c, ChainsExt.chainsOf s hT ff runtime c → ¬ c.Interior ⟨m, e.pc⟩ := fun c hc hint =>
  (ReachExt.entries_good (s := s) (hT := hT) (ff := ff) (runtime := runtime) hU extNone).funs _ _ _ found
    ⟨c, hc, hint⟩

include hU extNone in
/-- An exported entry of `U` lies in no chain interior. -/
theorem entry_safe : ∀ c, ChainsExt.chainsOf s hT ff runtime c →
    ∀ (call : BeamcProofs.Opt.FullPassSound.ExportedCall) pt, call.entry UU = some pt → ¬ c.Interior pt := by
  intro c hc call pt h hint
  unfold BeamcProofs.Opt.FullPassSound.ExportedCall.entry at h
  split at h
  · split at h
    · rename_i pc found
      cases h
      exact (ReachExt.entries_good (s := s) (hT := hT) (ff := ff) (runtime := runtime) hU extNone).exports
        _ _ _ _ found ⟨c, hc, hint⟩
    all_goals cases h
  · cases h

include s hT hU ff nh hverify hd ids exportArity extNone in
/-- **`T ⊑ U`** on `programExt`. -/
theorem split_stage_ext :
    BeamcProofs.Top.StageEntered runtime external funIndex (replaceFunction p sl u) (replaceFunction p sl g) := by
  have code := splitCodeExt s hT hU ff nh hverify hd ids exportArity extNone runtime
  refine ⟨⟨UU, TT, hU, hT, ?_, ?_, ?_, ?_⟩, UU, TT, hU, hT, ?_, ?_⟩
  · have tU := hU
    have tT := hT
    rw [programExt_eq_with] at tU tT
    rw [(programWith_tables tT).1, (programWith_tables tU).1]
    rfl
  · rw [CodeExt.funs_eq s.twinProgs hT hU]
  · intro call
    rw [entry_eq s hT hU]
  · intro call process sU sT _ _ hs ht
    rw [entry_eq s hT hU, hs] at ht
    cases Option.some.inj ht
    intro safe
    exact ⟨StepExt.splitHop code sU process call.args
      (fun c hc => entry_safe s hT hU ff extNone runtime c hc call sU hs) safe⟩
  · rw [CodeExt.funs_eq s.twinProgs hT hU]
  · intro m i eU eT process args hs ht
    rw [CodeExt.funs_eq s.twinProgs hT hU, hs] at ht
    cases Option.some.inj ht
    intro safe
    exact ⟨StepExt.splitHop code ⟨m, eU.pc⟩ process args (local_safe s hT hU ff extNone runtime hs) safe⟩
end

/-- **`split_wide_ops` is a resumable stage on `programExt`**: the program with the split function
refines the original program. -/
theorem wide_stage_ext {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} (s : Setup p sl f g u) {external : FullMachine.Exports} {S TT UU : FullSsa.Program}
    (hS : programExt p external funIndex = some S)
    (hT : programExt (replaceFunction p sl g) external funIndex = some TT)
    (hU : programExt (replaceFunction p sl u) external funIndex = some UU) (ff : FFacts f)
    (nh : ChainsExt.NoHandlerFail s) (hverify : ssa.verify.verify_code f = ok 0#u8)
    (hd : BeamcProofs.Ssa.HeaderOK f)
    (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds (replaceFunction p sl u))
    (exportArity : ∀ m n a id, (programLink (funIndex := none) (replaceFunction p sl u)).exportId m n a = some id →
      id.val = u.id.val → a = f.param_types.val.length)
    (outside : LowerRtReductionLink.ExternalOutside external f.mod_atom.val)
    {World : Type} (runtime : Runtime World) :
    BeamcProofs.Top.StageEntered runtime external funIndex p (replaceFunction p sl g) := by
  have umod : u.mod_atom = f.mod_atom := by rw [s.uShape]
  have extNone : ∀ n a pc, external u.mod_atom.val n a = .function pc → False :=
    fun n a pc h => outside n a pc (by rw [← umod]; exact h)
  obtain ⟨all, hsplit⟩ := s.split
  have shape := padded_shape hsplit s.uShape s.ulen fun b h1 h2 h3 =>
    ⟨(s.blocks b h1 h2 h3).2.1, (s.tri h1 h2 h3).padRows⟩
  exact (LowerRtResumable.erased_stage_ext .heap runtime s.atSlot shape outside hS hU
    ⟨LowerRtReductionLink.waitNextKept_strip_check (check := .heap) (atSlot := s.atSlot) hS,
      LowerRtReductionLink.waitNextKept_strip_check (check := .heap)
        (atSlot := LowerRtReductionLink.replacement_at s.atSlot u) hU⟩).trans
    (split_stage_ext s hT hU ff nh hverify hd ids exportArity extNone runtime)

/-! ## Explicit `SyncStep` commutation (`Wall 1 A2`, Lead Option 1) -/

open private continuation from BeamcProofs.Opt.Extracted.CoreToFullSsa

private theorem pure_of_instr {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {rd ra : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {fail : Option ssa.BlockId}
    {b : PrimBlock} (hp : ∃ p, BeamcProofs.Opt.Extracted.CoreToFullSsa.prim op = some p ∧ StepExt.PureChainOp p)
    (hi : BeamcProofs.Opt.Extracted.CoreToFullSsa.instr f base entry (.Prim rd op ra fail) link = some (.prim b)) :
    StepExt.PureChainOp b.op := by
  obtain ⟨p, hpop, hpure⟩ := hp
  have notBif : ∀ x y z, op ≠ .Bif x y z := by
    rintro x y z rfl; simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.prim] at hpop
  cases op
  case Bif x y z => exact absurd rfl (notBif x y z)
  all_goals
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.instr, hpop, Option.bind_eq_bind, Option.bind_some] at hi
    cases hc : continuation f base fail <;> rw [hc] at hi <;> simp only [Option.bind_none, Option.bind_some, Option.pure_def, Option.some.injEq, Block.prim.injEq] at hi
    · cases hi
    · subst hi
      cases p <;> simp_all [StepExt.PureChainOp, BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep]

private theorem mapM_getElem_of_eq {α β : Type} {g : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys →
      ∀ j (h1 : j < xs.length) (h2 : j < ys.length), g xs[j] = some ys[j]
  | [], [], _, j, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | x :: xs, y :: ys, h, j, h1, h2 => by
    simp only [List.mapM_cons] at h
    cases hx : g x with
    | none => simp [hx] at h
    | some y' =>
      cases hxs : xs.mapM g with
      | none => simp [hx, hxs] at h
      | some ys' =>
        simp only [hx, hxs, Option.some.injEq, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases j with
        | zero => simpa using hx
        | succ j => exact mapM_getElem_of_eq hxs j (by simpa using h1) (by simpa using h2)

private theorem pureOps_of_chainOut {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Link} {ins : ssa.SsaInstr} {rows : Slice ssa.SsaInstr} {n0 : Usize}
    {types : Slice ssa.ValType} {World : Type} {runtime : Runtime World} {m : Nat}
    (hok : lower_rt.split_chunks_ok ins rows n0 types = ok true)
    (co : Dispatch.ChainOut runtime m f base entry link n0.val ins rows.val) :
    (∀ i (h : i < co.prows.length), StepExt.PureChainOp co.prows[i].op) ∧
      StepExt.PureChainOp co.wide.op := by
  obtain ⟨dsts, op, args, fail, rfl, kinds⟩ := Check.split_chunks_ok_cases hok
  have origPure : ∃ p, BeamcProofs.Opt.Extracted.CoreToFullSsa.prim op = some p ∧ StepExt.PureChainOp p := by
    rcases kinds with ⟨kind, hk, nz, -⟩ | ⟨size, idxs, inplace, rfl, -⟩ | ⟨rfl, -⟩
    · rcases Check.map_put_kind_ok hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ | z
      · exact ⟨.putMapAssoc, rfl, trivial⟩
      · exact ⟨.putMapExact, rfl, trivial⟩
      · omega
    · exact ⟨.updateRecord size.val (idxs.val.map (·.val)), rfl, trivial⟩
    · exact ⟨.getMapElements, rfl, trivial⟩
  refine ⟨?_, pure_of_instr origPure co.wideTranslated⟩
  intro i hi
  have hi' : i < rows.val.length := by rw [← co.length]; exact hi
  have htr := mapM_getElem_of_eq co.translated i hi' (by simpa using hi)
  simp only [List.getElem_map] at htr
  rcases kinds with ⟨kind, hk, nz, hc⟩ | ⟨size, idxs, inplace, rfl, hc⟩ | ⟨rfl, hc⟩
  · obtain ⟨_, _, _, _, ⟨P, _, _, each⟩, -, -⟩ := Check.map_put_chain_ok_spec hk nz hc
    obtain ⟨rd, ra, hrow, _, _⟩ := (each i hi').1
    rw [hrow] at htr
    exact pure_of_instr origPure htr
  · obtain ⟨_, _, _, _, ⟨P, _, _, each⟩, -, -⟩ := Check.update_record_chain_ok_spec hc
    obtain ⟨rd, ri, inplace', ra, hrow, _⟩ := each i hi'
    rw [hrow] at htr
    exact pure_of_instr ⟨.updateRecord size.val (ri.val.map (·.val)), rfl, trivial⟩ htr
  · obtain ⟨hodd, _, _, Q, _, hlead, hL, hmid, -⟩ := Check.map_get_chunks_ok_spec hc
    have hrow_ok : ∃ rd ra, rows.val[i] = .Prim rd .MapGetElements ra fail := by
      set L := rows.val.length / 2
      by_cases h1 : i < L
      · obtain ⟨_, _, ⟨rd, ra, hrow, _⟩, _⟩ := (hlead i h1).1
        exact ⟨rd, ra, hrow⟩
      · by_cases h2 : i = L
        · subst h2
          obtain ⟨rd, ra, hrow, _⟩ := hmid
          exact ⟨rd, ra, hrow⟩
        · have hc_lt : i - (L + 1) < L := by omega
          have heq : L + 1 + (i - (L + 1)) = i := by omega
          obtain ⟨_, _, _, ⟨rd, ra, hrow, _⟩, _⟩ := (hlead (i - (L + 1)) hc_lt).1
          simp only [heq] at hrow
          exact ⟨rd, ra, hrow⟩
    obtain ⟨rd, ra, hrow⟩ := hrow_ok
    rw [hrow] at htr
    exact pure_of_instr ⟨.getMapElements, rfl, trivial⟩ htr

section Sync
variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
  (s : Setup p sl f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}
  (hT : programExt (replaceFunction p sl g) external funIndex = some TT)
  (hU : programExt (replaceFunction p sl u) external funIndex = some UU) (ff : FFacts f)
  (nh : ChainsExt.NoHandlerFail s) (hverify : ssa.verify.verify_code f = ok 0#u8)
  (hd : BeamcProofs.Ssa.HeaderOK f)
  (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds (replaceFunction p sl u))
  (exportArity : ∀ m n a id, (programLink (funIndex := none) (replaceFunction p sl u)).exportId m n a = some id →
      id.val = u.id.val → a = f.param_types.val.length)
  (extNone : ∀ n a pc, external u.mod_atom.val n a = .function pc → False)
  {World : Type} (runtime : Runtime World)
  {commutes : Nat → Nat → Nat → Prop}
  {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}

include s hT hU ff nh hverify hd ids exportArity extNone in
/-- **`T ⊑ U`** on `programExt`, preserving explicit `SyncStep`. -/
theorem split_stage_ext_sync :
    BeamcProofs.Top.StageResumableSync runtime commutes drainPrefix external funIndex
      (replaceFunction p sl u) (replaceFunction p sl g) := by
  have code := splitCodeExt s hT hU ff nh hverify hd ids exportArity extNone runtime
  have pureRows : ∀ c, ChainsExt.chainsOf s hT ff runtime c →
      (∀ i (h : i < c.rows.length), StepExt.PureChainOp c.rows[i].op) ∧
        StepExt.PureChainOp c.wide.op := by
    intro c hc
    obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
    have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
    have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
    exact pureOps_of_chainOut ((s.tri hb hg hu).sites_ok site hs).ok
      (Classical.choice (ChainsExt.site_chainOut s hT ff placed heb hb hs runtime))
  refine ⟨UU, TT, hU, hT, ?_, ?_, ?_, ?_⟩
  · have tU := hU
    have tT := hT
    rw [programExt_eq_with] at tU tT
    rw [(programWith_tables tT).1, (programWith_tables tU).1]
    rfl
  · rw [CodeExt.funs_eq s.twinProgs hT hU]
  · intro call
    rw [entry_eq s hT hU]
  · intro call process sU sT _ _ hs ht
    rw [entry_eq s hT hU, hs] at ht
    cases Option.some.inj ht
    intro safe
    exact ⟨StepExt.splitHopSync code
      (ReachExt.inv_ok_cut (s := s) (hT := hT) (ff := ff) (runtime := runtime) hU nh hverify extNone)
      (ReachExt.landOk_ok_cut (s := s) (hT := hT) (ff := ff) (runtime := runtime) hU nh hverify extNone)
      (ReachExt.entry_ok_cut (s := s) (hT := hT) (ff := ff) (runtime := runtime) hU nh hverify extNone)
      pureRows sU process call.args
      (fun c hc => entry_safe s hT hU ff extNone runtime c hc call sU hs)
      (fun n tr st seg => safe n tr st seg)⟩
end Sync

/-- **`split_wide_ops` is a sync-preserving resumable stage on `programExt`.** -/
theorem wide_stage_ext_sync {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    (s : Setup p sl f g u) {external : FullMachine.Exports} {S TT UU : FullSsa.Program}
    (hS : programExt p external funIndex = some S)
    (hT : programExt (replaceFunction p sl g) external funIndex = some TT)
    (hU : programExt (replaceFunction p sl u) external funIndex = some UU) (ff : FFacts f)
    (nh : ChainsExt.NoHandlerFail s) (hverify : ssa.verify.verify_code f = ok 0#u8)
    (hd : BeamcProofs.Ssa.HeaderOK f)
    (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds (replaceFunction p sl u))
    (exportArity : ∀ m n a id, (programLink (funIndex := none) (replaceFunction p sl u)).exportId m n a = some id →
      id.val = u.id.val → a = f.param_types.val.length)
    (outside : LowerRtReductionLink.ExternalOutside external f.mod_atom.val)
    {World : Type} (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop} :
    BeamcProofs.Top.StageResumableSync runtime commutes drainPrefix external funIndex
      p (replaceFunction p sl g) := by
  have umod : u.mod_atom = f.mod_atom := by rw [s.uShape]
  have extNone : ∀ n a pc, external u.mod_atom.val n a = .function pc → False :=
    fun n a pc h => outside n a pc (by rw [← umod]; exact h)
  obtain ⟨all, hsplit⟩ := s.split
  have shape := padded_shape hsplit s.uShape s.ulen fun b h1 h2 h3 =>
    ⟨(s.blocks b h1 h2 h3).2.1, (s.tri h1 h2 h3).padRows⟩
  exact (LowerRtResumable.erased_stage_ext_sync .heap runtime s.atSlot shape outside hS hU
    ⟨LowerRtReductionLink.waitNextKept_strip_check (check := .heap) (atSlot := s.atSlot) hS,
      LowerRtReductionLink.waitNextKept_strip_check (check := .heap)
        (atSlot := LowerRtReductionLink.replacement_at s.atSlot u) hU⟩).trans
    (split_stage_ext_sync s hT hU ff nh hverify hd ids exportArity extNone runtime)

private theorem not_isSyncOrCheck_of_pureChainOp
    {code : FullSsa.Program} {m pc : Nat} {pb : FullSsa.PrimBlock}
    (hblk : (code.blocks m)[pc]? = some (.prim pb))
    (hpure : StepExt.PureChainOp pb.op) :
    ¬ (BeamcProofs.Top.isSyncCallBlock (.prim pb) ∨
       LowerRtReductionTrace.ErasableCheck (.prim pb)) := by
  rintro (hc | her)
  · rcases pb with ⟨op, args, repl, fail⟩
    cases op <;> simp [StepExt.PureChainOp] at hpure <;>
      simp [BeamcProofs.Top.isSyncCallBlock] at hc
  · rcases pb with ⟨op, args, repl, fail⟩
    cases her
    simp [StepExt.PureChainOp] at hpure

private theorem atSyncChainOf_of_splitCodeExt
    {World : Type} {runtime : Runtime World}
    {T U : FullSsa.Program} {chains : Step.ChainSite → Prop}
    {In : FullMachine.Point → Prop} {F : Nat → Prop}
    (code : StepExt.SplitCodeExt runtime T U chains In F)
    (pureRows : ∀ c, chains c →
      (∀ i (h : i < c.rows.length), StepExt.PureChainOp (c.rows[i]'h).op) ∧
      StepExt.PureChainOp c.wide.op)
    {m pc : Nat}
    (hs : BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck T m pc) :
    BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck U m pc := by
  induction hs with
  | @call m pc blk hblk hc =>
    have hnot : ¬ ∃ c, chains c ∧ c.m = m ∧ c.a ≤ pc ∧ pc < c.a + c.rows.length := by
      rintro ⟨c, hc', rfl, hlo, hhi⟩
      have hidx : pc - c.a < c.rows.length := by omega
      have hrow := code.tRow c hc' (pc - c.a) hidx
      rw [show c.a + (pc - c.a) = pc by omega] at hrow
      rw [hrow] at hblk
      cases hblk
      exact not_isSyncOrCheck_of_pureChainOp hrow ((pureRows c hc').1 (pc - c.a) hidx) (.inl hc)
    have hsame := code.same m pc hnot
    rw [hblk] at hsame
    exact .call hsame.symm hc
  | @check m pc blk hblk her _ ih =>
    have hnot : ¬ ∃ c, chains c ∧ c.m = m ∧ c.a ≤ pc ∧ pc < c.a + c.rows.length := by
      rintro ⟨c, hc', rfl, hlo, hhi⟩
      have hidx : pc - c.a < c.rows.length := by omega
      have hrow := code.tRow c hc' (pc - c.a) hidx
      rw [show c.a + (pc - c.a) = pc by omega] at hrow
      rw [hrow] at hblk
      cases hblk
      cases her
      exact not_isSyncOrCheck_of_pureChainOp hrow ((pureRows c hc').1 (pc - c.a) hidx) (.inr (.heap _))
    have hsame := code.same m pc hnot
    rw [hblk] at hsame
    exact .check hsame.symm her ih

private theorem atSyncChainOf_of_relatedSync
    {World : Type} {runtime : Runtime World}
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {T U : FullSsa.Program} {chains : Step.ChainSite → Prop}
    {In : FullMachine.Point → Prop} {F : Nat → Prop}
    (code : StepExt.SplitCodeExt runtime T U chains In F)
    (pureRows : ∀ c, chains c →
      (∀ i (h : i < c.rows.length), StepExt.PureChainOp (c.rows[i]'h).op) ∧
      StepExt.PureChainOp c.wide.op)
    {t u : FullMachine.State World}
    (hrel : StepExt.RelatedSync runtime commutes drainPrefix U chains In F t u)
    (hs : BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck T t.currentModule t.frame.point.pc) :
    BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck U u.currentModule u.frame.point.pc := by
  rcases hrel with ⟨-, -, ⟨heq, _⟩ | ⟨c, i, t0, u0, hc, -, -, ins⟩⟩
  · have hpt : t.frame.point = u.frame.point := by
      have := congrArg (fun s : FullMachine.State World => s.frame.point) heq
      simpa [Scrub.state, Scrub.frame] using this
    have hmod : t.currentModule = u.currentModule := by
      change t.frame.point.modAtom = u.frame.point.modAtom
      rw [hpt]
    have hpc : t.frame.point.pc = u.frame.point.pc := congrArg FullMachine.Point.pc hpt
    rw [← hmod, ← hpc]
    exact atSyncChainOf_of_splitCodeExt code pureRows hs
  · obtain ⟨regs, p, -, rfl⟩ := ins.tState
    have hrow := code.tRow c hc i ins.lt
    have hmod : (Step.place t0 (c.a + i) regs p).currentModule = c.m := by
      change t0.frame.point.modAtom = c.m
      rw [ins.t0At]
    have hpc : (Step.place t0 (c.a + i) regs p).frame.point.pc = c.a + i := rfl
    have hblkT : (T.blocks (Step.place t0 (c.a + i) regs p).currentModule)[
        (Step.place t0 (c.a + i) regs p).frame.point.pc]? = some (.prim (c.rows[i]'ins.lt)) := by
      rw [hmod, hpc]; exact hrow
    cases hs with
    | call hblk hc' =>
      rw [hblkT] at hblk; cases hblk
      exact absurd (.inl hc') (not_isSyncOrCheck_of_pureChainOp hblkT ((pureRows c hc).1 i ins.lt))
    | check hblk her _ =>
      rw [hblkT] at hblk; cases hblk
      exact absurd (.inr her) (not_isSyncOrCheck_of_pureChainOp hblkT ((pureRows c hc).1 i ins.lt))

section SyncAt
variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
  (s : Setup p sl f g u) {external : FullMachine.Exports} {TT UU : FullSsa.Program}
  (hT : programExt (replaceFunction p sl g) external funIndex = some TT)
  (hU : programExt (replaceFunction p sl u) external funIndex = some UU) (ff : FFacts f)
  (nh : ChainsExt.NoHandlerFail s) (hverify : ssa.verify.verify_code f = ok 0#u8)
  (hd : BeamcProofs.Ssa.HeaderOK f)
  (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds (replaceFunction p sl u))
  (exportArity : ∀ m n a id, (programLink (funIndex := none) (replaceFunction p sl u)).exportId m n a = some id →
      id.val = u.id.val → a = f.param_types.val.length)
  (extNone : ∀ n a pc, external u.mod_atom.val n a = .function pc → False)
  {World : Type} (runtime : Runtime World)
  {commutes : Nat → Nat → Nat → Prop}
  {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}

include s hT hU ff nh hverify hd ids exportArity extNone in
/-- **`T ⊑ U`** on `programExt`, preserving explicit `SyncStep` and `AtSyncChainOf ErasableCheck`. -/
theorem split_stage_ext_syncAt :
    BeamcProofs.Top.StageResumableSyncAt runtime commutes drainPrefix
      (fun P x => BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck P x.currentModule x.frame.point.pc)
      external funIndex (replaceFunction p sl u) (replaceFunction p sl g) := by
  have code := splitCodeExt s hT hU ff nh hverify hd ids exportArity extNone runtime
  have pureRows : ∀ c, ChainsExt.chainsOf s hT ff runtime c →
      (∀ i (h : i < c.rows.length), StepExt.PureChainOp c.rows[i].op) ∧
        StepExt.PureChainOp c.wide.op := by
    intro c hc
    obtain ⟨base, placed, placedU, eb, heb, b, hb, site, hs, rfl⟩ := hc
    have hg : b < g.blocks.val.length := by rw [s.glen]; exact hb
    have hu : b < u.blocks.val.length := by rw [s.ulen]; exact hg
    exact pureOps_of_chainOut ((s.tri hb hg hu).sites_ok site hs).ok
      (Classical.choice (ChainsExt.site_chainOut s hT ff placed heb hb hs runtime))
  refine ⟨UU, TT, hU, hT, ?_, ?_, ?_, ?_⟩
  · have tU := hU
    have tT := hT
    rw [programExt_eq_with] at tU tT
    rw [(programWith_tables tT).1, (programWith_tables tU).1]
    rfl
  · rw [CodeExt.funs_eq s.twinProgs hT hU]
  · intro call
    rw [entry_eq s hT hU]
  · intro call process sU sT _ _ hs ht
    rw [entry_eq s hT hU, hs] at ht
    cases Option.some.inj ht
    intro safe
    exact ⟨StepExt.splitHopSync code
      (ReachExt.inv_ok_cut (s := s) (hT := hT) (ff := ff) (runtime := runtime) hU nh hverify extNone)
      (ReachExt.landOk_ok_cut (s := s) (hT := hT) (ff := ff) (runtime := runtime) hU nh hverify extNone)
      (ReachExt.entry_ok_cut (s := s) (hT := hT) (ff := ff) (runtime := runtime) hU nh hverify extNone)
      pureRows sU process call.args
      (fun c hc => entry_safe s hT hU ff extNone runtime c hc call sU hs)
      (fun n tr st seg => safe n tr st seg),
      fun rel hsync => atSyncChainOf_of_relatedSync code pureRows rel hsync⟩
end SyncAt

/-- **`split_wide_ops` is a sync-preserving resumable stage on `programExt`, with `AtSyncChainOf ErasableCheck`.** -/
theorem wide_stage_ext_syncAt {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    (s : Setup p sl f g u) {external : FullMachine.Exports} {S TT UU : FullSsa.Program}
    (hS : programExt p external funIndex = some S)
    (hT : programExt (replaceFunction p sl g) external funIndex = some TT)
    (hU : programExt (replaceFunction p sl u) external funIndex = some UU) (ff : FFacts f)
    (nh : ChainsExt.NoHandlerFail s) (hverify : ssa.verify.verify_code f = ok 0#u8)
    (hd : BeamcProofs.Ssa.HeaderOK f)
    (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds (replaceFunction p sl u))
    (exportArity : ∀ m n a id, (programLink (funIndex := none) (replaceFunction p sl u)).exportId m n a = some id →
      id.val = u.id.val → a = f.param_types.val.length)
    (outside : LowerRtReductionLink.ExternalOutside external f.mod_atom.val)
    {World : Type} (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop} :
    BeamcProofs.Top.StageResumableSyncAt runtime commutes drainPrefix
      (fun P x => BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck P x.currentModule x.frame.point.pc)
      external funIndex p (replaceFunction p sl g) := by
  have umod : u.mod_atom = f.mod_atom := by rw [s.uShape]
  have extNone : ∀ n a pc, external u.mod_atom.val n a = .function pc → False :=
    fun n a pc h => outside n a pc (by rw [← umod]; exact h)
  obtain ⟨all, hsplit⟩ := s.split
  have shape := padded_shape hsplit s.uShape s.ulen fun b h1 h2 h3 =>
    ⟨(s.blocks b h1 h2 h3).2.1, (s.tri h1 h2 h3).padRows⟩
  exact (LowerRtResumable.erased_stage_ext_syncAt .heap runtime s.atSlot shape outside hS hU
    ⟨LowerRtReductionLink.waitNextKept_strip_check (check := .heap) (atSlot := s.atSlot) hS,
      LowerRtReductionLink.waitNextKept_strip_check (check := .heap)
        (atSlot := LowerRtReductionLink.replacement_at s.atSlot u) hU⟩).trans
    (split_stage_ext_syncAt s hT hU ff nh hverify hd ids exportArity extNone runtime)

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.StageExt

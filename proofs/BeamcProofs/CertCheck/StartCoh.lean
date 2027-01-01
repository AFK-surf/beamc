import BeamcProofs.CertCheck.StartWords
import BeamcProofs.CertCheck.BootContract
import BeamcProofs.CertCheck.SegprodGcStub

/-!
# A cut's run clause from the machine's words (rule 12, CUT-P-ENDS)

`BootContract.boot_run` is the entry cut's run clause (`CutContract`'s last conjunct); `cut_run` is any cut's, from
what a path that ends there leaves:

* `hloc`: every contract location holds its meaning's word (`LocHolds`): the word `w u` of a source value `u`, one
  word per value (CUT-ONE-WORD), or the activation's entry word of a callee-saved register;
* `hP`: every value the contract names is defined in the source's registers, with its declared lane, and its word
  represents it through the activation's view (CUT-NAMED-DEFINED);
* `hrg`: the regions lie in the machine's zones; `hcr`: the constants (`ConstRegs`) at the cut's position.

The source environment `cutEs` binds the named values only, so nothing is asked of the other registers.
Consumer: `StepW`'s `.plain` clause at a path's last step.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.StartCoh

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.SsaSym hiding Arena Node
open BeamcProofs.SsaSym.W
open BeamcProofs.Spec FullMachine
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.BootStart
open BeamcProofs.CertCheck.BootCoh (wA lt_of_get reachL_leaf ρb_csr applyWrites_self)
open BeamcProofs.CertCheck.BootSrc (bootEs bootEs_val vnOf vnOf_hP boot_valLink)
open BeamcProofs.CertCheck.BootContract (bootE bootE_opqFree)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.StartWords
open BeamcProofs.CertCheck.Live (StateNode)
open BeamcProofs.CertCheck.LiveStep (ReachL)
open BeamcProofs.CertCheck.LiveWalk (Cov StateNodeF)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)

variable {World : Type}

/-- A stack location's displacement, as `loc_node` adds it. -/
def slotDisp (off : I32) : BitVec 64 := (IScalar.hcast .U64 (IScalar.cast .I64 off) : U64).bv

/-- A `ctx` location's displacement. -/
def ctxDisp (off : U32) : BitVec 64 := (UScalar.cast .U64 off : U64).bv

/-- The word in a location of the machine: a register, or the stack or `ctx` word at the location's displacement. -/
def locWord (R : Reads) (sp ctx : BitVec 64) : MachLoc → BitVec 64
  | .Reg r => R.reg r.val
  | .Slot off => R.mem.read64 (sp + slotDisp off)
  | .CtxWord off => R.mem.read64 (ctx + ctxDisp off)

/-- The word of a simple meaning: value `u`'s, or the entry word. -/
def meanWord (w entryCsr : Nat → BitVec 64) : LocMeaning → BitVec 64
  | .Val _ (.Val u) => w u.val
  | .Val _ _ => 0
  | .EntryWord reg => entryCsr (UScalar.cast .U8 reg).val

/-- Every contract location holds its meaning's word. -/
def LocHolds (locs : List (MachLoc × LocMeaning)) (R : Reads) (sp ctx : BitVec 64) (w entryCsr : Nat → BitVec 64) :
    Prop := ∀ e ∈ locs, locWord R sp ctx e.1 = meanWord w entryCsr e.2

/-- The contract names source value `u`. -/
def Named (locs : List (MachLoc × LocMeaning)) (u : Nat) : Prop :=
  ∃ (l : MachLoc) (lane : U8) (u' : U32), (l, .Val lane (.Val u')) ∈ locs ∧ u'.val = u

/-- A simple meaning's node: a named value's `Val`, or a `Csr`. -/
theorem mean_cases {A : Arena} {locs : List (MachLoc × LocMeaning)} {l : MachLoc} {m : LocMeaning} {x : Nat}
    (hin : (l, m) ∈ locs) (h : MeanNode A m x) {w entryCsr : Nat → BitVec 64} :
    (∃ u, A.nodes.val[x]? = some (.Val u) ∧ Named locs u.val ∧ meanWord w entryCsr m = w u.val) ∨
      ∃ k, A.nodes.val[x]? = some (.Csr k) ∧ meanWord w entryCsr m = entryCsr k.val := by
  rcases h with ⟨lane, u, rfl, h⟩ | ⟨reg, rfl, h⟩
  · exact Or.inl ⟨u, h, ⟨l, lane, u, hin, rfl⟩, rfl⟩
  · exact Or.inr ⟨_, h, rfl⟩

/-- **`CohAtE` at any cut.** -/
theorem start_cohAtE {Zn : Region.Zones} {f : BeamcCore.Opt.ssa.SsaFunction}
    {locs : List (MachLoc × LocMeaning)} {hr : U32} {ar0 ar : Arena} {st : certcheck_mach.MState}
    {lits : certcheck_word.Lits} {R : Reads} {E : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} {w entryCsr : Nat → BitVec 64} {d : BitVec 64} {flv : Nat → FlagState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    (es : StartWords.StartWords f locs hr ar0 ar st lits) (fa : Walk.Facts ar) (opq : OpqFree E)
    (hvn : E.valNode = bootValNode (wArena ar) vn)
    (hP : ∀ u, Named locs u → ∃ t x, vn u = some (t, x) ∧ BeamcProofs.Sim.LaneRepr E.view t (w u) x)
    (hloc : LocHolds locs R E.spEntry E.ctx w entryCsr) (hcsr : ∀ k, E.csr k = some (entryCsr k))
    (hd : R.reg hr.val = d) (hmemE : E.memAt 0 = some R.mem) (hviewE : E.view = E.memAt.view 0)
    (hrg : Region.RegionFacts Zn (Eb (wArena ar) E ρ φ w d flv (bootLive (wArena ar) (Named locs)))
      (ρb (wArena ar) E ρ φ w d flv) st)
    (memSpCtx : BeamcProofs.CertCheck.Coh.MemSpCtx Zn ar (ρb (wArena ar) E ρ φ w d flv) st.mem.val) :
    CohAtE Zn R lits (ar, st) (Eb (wArena ar) E ρ φ w d flv (bootLive (wArena ar) (Named locs)))
      (ρb (wArena ar) E ρ φ w d flv) (φb (wArena ar) E ρ φ w d flv) := by
  have fa' := fa
  obtain ⟨wf, fu, no, sm, -⟩ := fa'
  have regs := es.regs no
  have pv := boot_pathVal wf fu opq ρ φ w d flv (bootLive (wArena ar) (Named locs)) (boot_hv hvn hP)
  have sv := PathValBridge.SumVal.ofPathVal pv sm
  -- a location's node holds its word
  have nodeWord : ∀ {l m x}, (l, m) ∈ locs → MeanNode ar m x →
      ρb (wArena ar) E ρ φ w d flv x = locWord R E.spEntry E.ctx l := by
    intro l m x hin hn
    rw [hloc _ hin]
    rcases mean_cases (w := w) (entryCsr := entryCsr) hin hn with ⟨u, h, -, e⟩ | ⟨k, h, e⟩
    · rw [ρb_val wf (wA h), e]
    · rw [ρb_csr wf (wA h), hcsr, e]; rfl
  have memFact : ∀ e ∈ st.mem.val,
      R.mem.read64 (ρb (wArena ar) E ρ φ w d flv e.1.val) = ρb (wArena ar) E ρ φ w d flv e.2.2.val := by
    intro e he
    obtain ⟨-, l, m, leaf, disp, c, hin, hlf, hn, ha, -⟩ := es.mem e he
    obtain ⟨hv, hc⟩ := hn no
    rw [ha _ ar sv (List.prefix_refl _) no, nodeWord hin hv]
    cases l with
    | Reg r => cases hlf
    | Slot off => cases hlf; rw [pv.spEntry c.val (wA hc)]; rfl
    | CtxWord off => cases hlf; rw [pv.ctx c.val (wA hc)]; rfl
  have nodeLt : ∀ {m x}, MeanNode ar m x → x < ar.nodes.val.length := by
    rintro m x (⟨_, _, _, h⟩ | ⟨_, _, h⟩) <;> exact lt_of_get h
  have regLt : ∀ r x, RegHolds st r x → x < ar.nodes.val.length := by
    intro r x hx
    rcases regs r x hx with ⟨rg, m, -, -, h⟩ | ⟨-, k, h⟩
    · exact nodeLt h
    · exact lt_of_get h
  have termNode : ∀ t ∈ st.terms.val, ∃ u, ar.nodes.val[t.val]? = some (.Val u) ∧ Named locs u.val := by
    intro t ht
    obtain ⟨l, lane, u, hin, -, hn⟩ := es.terms t ht
    exact ⟨u, hn no, l, lane, u, hin, rfl⟩
  refine boot_cohAtE fa opq ⟨es.sorted, regLt, Or.inl es.flags⟩
    (fun e he => by
      obtain ⟨-, l, m, leaf, disp, c, hin, hlf, hn, -, hrc⟩ := es.mem e he
      exact ⟨(hrc ar (List.prefix_refl _) no).1, nodeLt (hn no).1⟩)
    ⟨fun hroom => by rw [es.room] at hroom; simp at hroom,
     fun t ht => by obtain ⟨u, hu, -⟩ := termNode t ht; exact lt_of_get hu,
     fun b hb => by rw [es.ctx_slots] at hb; cases hb⟩
    es.lits es.flags (boot_hv hvn hP) ?_ ?_ (fun x hx => (es.mem x hx).1) memSpCtx hrg ?_
    es.memFacts (fun M hM j hj _ => by
      have hM' : E.memAt 0 = some M := by rw [es.epoch] at hM; exact hM
      rw [hmemE] at hM'; cases hM'
      exact memFact _ (List.getElem_mem hj)) (by rw [es.epoch]; exact hviewE)
  · -- registers
    intro r x hx
    rcases regs r x hx with ⟨rg, m, hin, rfl, h⟩ | ⟨hrr, k, h⟩
    · exact (nodeWord hin h).symm
    · rw [ρb_fresh wf (wA h), hrr, hd]
  · -- memory: the epoch-0 writes are the contract's memory locations, which memory already holds
    refine ⟨R.mem, ?_, ?_⟩
    · rw [es.epoch]; exact hmemE
    · exact (applyWrites_self _ _ _ memFact).symm
  · -- cover
    apply boot_cov
    intro x hx
    have hsn : StateNode st x := by
      rcases hx with hx | ⟨hf, -⟩
      · exact hx
      · exact absurd es.flags hf
    have ofNode : ∀ {l m x}, (l, m) ∈ locs → MeanNode ar m x → x < ar.nodes.val.length ∧
        ((∃ v, (wArena ar)[x]? = some (.Val v) ∧ Named locs v.val) ∨ ReachL (fun _ => False) (wArena ar) x) := by
      intro l m x hin h
      refine ⟨nodeLt h, ?_⟩
      rcases mean_cases (w := w) (entryCsr := entryCsr) hin h with ⟨u, h, hn, -⟩ | ⟨k, h, -⟩
      · exact Or.inl ⟨u, wA h, hn⟩
      · exact Or.inr (reachL_leaf (wA h) rfl rfl)
    have ofReg : ∀ r, RegHolds st r x → x < ar.nodes.val.length ∧
        ((∃ v, (wArena ar)[x]? = some (.Val v) ∧ Named locs v.val) ∨ ReachL (fun _ => False) (wArena ar) x) := by
      intro r hreg
      rcases regs r x hreg with ⟨rg, m, hin, -, h⟩ | ⟨-, k, h⟩
      · exact ofNode hin h
      · exact ⟨lt_of_get h, Or.inr (reachL_leaf (wA h) rfl rfl)⟩
    rcases hsn with ⟨e, he, hx⟩ | ⟨e, he, hxm⟩ | ⟨e, he, -⟩ | ⟨e, he, hx⟩ | ⟨t, ht, hx⟩
    · exact ofReg e.1.val ⟨e, he, rfl, hx⟩
    · obtain ⟨-, l, m, leaf, disp, c, hin, hlf, hn, -, hrc⟩ := es.mem e he
      rcases hxm with rfl | rfl
      · exact ⟨(hrc ar (List.prefix_refl _) no).1, Or.inr (hrc ar (List.prefix_refl _) no).2⟩
      · exact ofNode hin (hn no).1
    · rw [es.tags] at he; cases he
    · rw [es.eregs] at he; exact ofReg e.1.val ⟨e, he, rfl, hx⟩
    · obtain ⟨u, hu, hp⟩ := termNode t ht
      subst hx
      exact ⟨lt_of_get hu, Or.inl ⟨u, wA hu, hp⟩⟩

/-! ## The readable values are the named ones -/

theorem mark_readable_named {f : BeamcCore.Opt.ssa.SsaFunction} {k : BeamcCore.Opt.certfmt.ContractExt}
    {rd0 rd : alloc.vec.Vec Bool} (hk : ∀ x ∈ k.mach_locs.val, SimpleMean x.2)
    (h0 : ∀ v : Nat, rd0.val[v]? ≠ some true)
    (h : certcheck_mach.path_check.mark_readable f k rd0 = ok rd) :
    ∀ v : Nat, rd.val[v]? = some true → Named k.mach_locs.val v := by
  unfold certcheck_mach.path_check.mark_readable certcheck_mach.path_check.mark_readable_loop at h
  refine loop_success _ (fun x => ∀ v : Nat, x.2.1.val[v]? = some true → Named k.mach_locs.val v)
    (fun y => ∀ v : Nat, y.val[v]? = some true → Named k.mach_locs.val v) ?_ ?_ _ _
    (fun v hv => absurd hv (h0 v)) h
  · rintro ⟨f1, rd1, i⟩ x' inv step
    unfold certcheck_mach.path_check.mark_readable_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨l, m⟩, hp, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨f2, rd2⟩, hu, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step; subst step
      obtain ⟨hl, hp'⟩ := vidx_ok _ _ _ hp
      have hin : (l, m) ∈ k.mach_locs.val := by rw [hp']; exact List.getElem_mem hl
      rcases hk _ hin with ⟨lane, u, hm⟩ | ⟨reg, hm⟩ <;> (try dsimp only at hm) <;> subst hm
      · simp only [bind_ok] at hu
        split at hu
        · obtain ⟨iu, hiu, hu⟩ := (bind_eq_ok _ _ _).mp hu
          have eu : iu.val = u.val := by
            have e := Result.ok_injective hiu
            rw [← e]; scalar_tac
          obtain ⟨v3, hv3, hu⟩ := (bind_eq_ok _ _ _).mp hu
          ok_inj hu
          obtain ⟨-, rfl⟩ := hu
          intro v hv
          split at hv3
          · obtain ⟨i4, hi4, hv3⟩ := (bind_eq_ok _ _ _).mp hv3
            have e4 : i4.val = u.val := by
              have e := Result.ok_injective hi4
              rw [← e]; scalar_tac
            obtain ⟨⟨old, back⟩, hmut, hv3⟩ := (bind_eq_ok _ _ _).mp hv3
            obtain ⟨_, hset⟩ := BeamcProofs.Lift.AtomTable.vec_index_mut_ok hmut
            have e3 : back true = v3 := Result.ok_injective hv3
            subst e3
            by_cases hvu : v = u.val
            · subst hvu; exact ⟨l, lane, u, hin, rfl⟩
            · refine inv v ?_
              rw [hset, e4, List.getElem?_set_ne (Ne.symm hvu)] at hv
              exact hv
          · ok_inj hv3; subst hv3; exact inv v hv
        · ok_inj hu; obtain ⟨-, rfl⟩ := hu; exact inv
      · try dsimp only at hu
        ok_inj hu; obtain ⟨-, rfl⟩ := hu; exact inv
    · ok_inj step
  · rintro ⟨f1, rd1, i⟩ y inv step
    unfold certcheck_mach.path_check.mark_readable_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
    · ok_inj step; subst step; exact inv

/-- **`boot_run`'s `hnr`**: at the entry cut a readable value is a parameter, and no parameter is a raw stack
trace. -/
theorem start_raw {X : CutCtx World} {c : Nat} {ps : List U32}
    (hk : ∀ (hc : c < X.cert.contracts.val.length), ∀ x ∈ (X.cert.contracts.val[c]).mach_locs.val,
      BootEntry.EntryLocR ps X.abi.arg_locs.val x)
    (nr : ∀ p ∈ ps, ¬ BeamcProofs.SsaSym.Ext.RawId X.f p) :
    ∀ ar0 work work1 ar st env rd lits, StartRun X.f X.cert X.abi X.bifs c ar0 work work1 ar st env rd lits →
      ∀ v : BeamcCore.Opt.ssa.ValId, rd.val[v.val]? = some true → ¬ BeamcProofs.SsaSym.Ext.RawId X.f v := by
  intro ar0 work work1 ar st env rd lits hsr v hv
  obtain ⟨hkc, -, -, -, -, -, -, -, -, -, -, v14, -, -, -, -, -, -, -, -, -, -, -, -, h14, hrd, -⟩ := id hsr
  have simple : ∀ x ∈ (X.cert.contracts.val[c]).mach_locs.val, SimpleMean x.2 := by
    intro x hx
    rcases hk hkc x hx with ⟨lane, u, h, -⟩ | ⟨reg, h, -⟩ | ⟨lane, u, h, -⟩
    · exact .inl ⟨lane, u, h⟩
    · exact .inr ⟨reg, h⟩
    · exact .inl ⟨lane, u, h⟩
  obtain ⟨l, lane, u, hin, e⟩ := mark_readable_named simple (fun v => by
    rw [BeamcProofs.CertCheck.SegprodGcStub.resize_new_false h14]
    intro h
    have := List.eq_of_mem_replicate (List.mem_of_getElem? h)
    cases this) hrd v.val hv
  obtain rfl : u = v := UScalar.eq_of_val_eq e
  rcases hk hkc _ hin with ⟨lane', u', h, j, r, hj, -⟩ | ⟨reg, h, -⟩ | ⟨lane', u', h, j, r, hj, -⟩
  · cases h; exact nr _ (List.mem_of_getElem? hj)
  · cases h
  · cases h; exact nr _ (List.mem_of_getElem? hj)

/-! ## The source side -/

/-- The source environment at a cut: a named value is what the path that ended there saw of it (`vals`,
`EdgeEnd.seenVal`: its register, or for a marked value the tuple it is in memory), any other value has none. -/
noncomputable def cutEs (vals : Nat → Option FullVal) (lit : Nat → Option FullVal)
    (names : List String) (mark : Nat) (P : Nat → Prop) : Env :=
  open Classical in
  { bootEs (fun _ => none) [] lit names mark with val := fun n => if P n then vals n else none }

theorem cutEs_val {vals lit names mark} {P : Nat → Prop} (v : BeamcCore.Opt.ssa.ValId) (h : P v.val) :
    (cutEs vals lit names mark P).val v.val = vals v.val := if_pos h

/-- **The source side of a cut's contract**: nothing is bound yet, and the readable values are named. -/
theorem cut_src {f : BeamcCore.Opt.ssa.SsaFunction} {entry : List BeamcCore.Opt.ssa.ValId}
    {regs : RegFile} {vals lit : Nat → Option FullVal} {names : List String} {mark : Nat} {P : Nat → Prop}
    {ar : BeamcProofs.SsaSym.Arena} {ps : certcheck_mach.path_check.P} {pos : Nat × Nat}
    (hnone : ∀ i ∈ ps.env.val, i = ssa_sym.sym.NONE) (hrd : ∀ v : Nat, ps.readable.val[v]? = some true → P v)
    (seen : ∀ v : BeamcCore.Opt.ssa.ValId, P v.val →
      BeamcProofs.SsaSym.Ext.RegIs (cutEs vals lit names mark P) (BeamcProofs.SsaSym.Ext.RawId f v) (vals v.val) (regs (slot entry v)))
    (hcr : BeamcProofs.SsaSym.Ext.ConstRegs f (cutEs vals lit names mark P) entry regs pos) :
    BeamcProofs.SsaSym.Ext.EnvDenote ar (cutEs vals lit names mark P) f entry ps regs pos := by
  have none : ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat),
      (BeamcProofs.SsaSym.Ext.envOf ps)[v.val]? = some i → i = BeamcProofs.SsaSym.NONE := by
    intro v i hv
    unfold BeamcProofs.SsaSym.Ext.envOf at hv
    rw [List.getElem?_map] at hv
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hv
    rw [hnone x (List.mem_of_getElem? hx)]
    exact BeamcProofs.SsaSym.Ext.none_val
  exact ⟨fun v i hv ne => absurd (none v i hv) ne, fun v _ hr => by rw [cutEs_val v (hrd _ hr)]; exact seen v (hrd _ hr), hcr,
    fun v i hv ne => absurd (none v i hv) ne, fun v i hv ne => absurd (none v i hv) ne⟩

theorem cutEs_typed {f : BeamcCore.Opt.ssa.SsaFunction}
    {vals lit : Nat → Option FullVal} {names : List String} {mark : Nat} {locs : List (MachLoc × LocMeaning)}
    (hty : ∀ u : BeamcCore.Opt.ssa.ValId, Named locs u.val → ∃ t x, f.val_types.val[u.val]? = some t ∧
      vals u.val = some x ∧ LaneValue t x)
    (hlitT : ∀ n x, lit n = some x → FullVal.TermShape x) :
    EnvTyped f (cutEs vals lit names mark (Named locs)) := by
  refine ⟨fun n t x ht hx => ?_, hlitT⟩
  by_cases hn : Named locs n
  · obtain ⟨l, lane, u, hin, rfl⟩ := hn
    have hn' : Named locs u.val := ⟨l, lane, u, hin, rfl⟩
    rw [cutEs_val u hn'] at hx
    obtain ⟨t', x', ht', hx', hl⟩ := hty u hn'
    rw [ht] at ht'; rw [hx] at hx'
    cases ht'; cases hx'
    exact hl
  · have e : (cutEs vals lit names mark (Named locs)).val n = none := if_neg hn
    rw [e] at hx
    cases hx

/-! ## The run clause -/

/-- The base environment of a cut's run with arena `ar`. -/
noncomputable abbrev cutBase (X : CutCtx World) (vals : Nat → Option FullVal) (σt : BeamcProofs.Sim.MachEv.State World)
    (locs : List (MachLoc × LocMeaning)) (entryCsr : Nat → BitVec 64) (pin : EntryPin) (ar : Arena) : WEnv :=
  bootE (wArena ar) (vnOf X.f (cutEs vals X.link.literal X.names.names X.rawMark (Named locs)) (Named locs))
    pin.view (Reads.ofState σt.m) entryCsr pin.sp pin.ctx X.syms

/-- The environment of a cut's run. -/
noncomputable abbrev cutE (X : CutCtx World) (vals : Nat → Option FullVal) (σt : BeamcProofs.Sim.MachEv.State World)
    (locs : List (MachLoc × LocMeaning)) (w entryCsr : Nat → BitVec 64) (pin : EntryPin) (ar : Arena) : WEnv :=
  Eb (wArena ar) (cutBase X vals σt locs entryCsr pin ar) (fun _ => 0) (fun _ => (none, none)) w
    ((Reads.ofState σt.m).reg X.abi.heap_reg.val) (fun _ => (none, none)) (bootLive (wArena ar) (Named locs))

/-- The valuation of a cut's run. -/
noncomputable abbrev cutρ (X : CutCtx World) (vals : Nat → Option FullVal) (σt : BeamcProofs.Sim.MachEv.State World)
    (locs : List (MachLoc × LocMeaning)) (w entryCsr : Nat → BitVec 64) (pin : EntryPin) (ar : Arena) :
    Nat → BitVec 64 :=
  ρb (wArena ar) (cutBase X vals σt locs entryCsr pin ar) (fun _ => 0) (fun _ => (none, none)) w
    ((Reads.ofState σt.m).reg X.abi.heap_reg.val) (fun _ => (none, none))

/-- **The run clause of any cut** (`CutContract`'s last conjunct). `vals`: what the path that ended here saw of the
named values, in the environment `Es0`; the registers agree with it (`RegIs`). -/
theorem cut_run {vals : Nat → Option FullVal} {Es0 : Env} {X : CutCtx World} {entryCsr : Nat → BitVec 64} {c : Nat} {σs : State World}
    {σt : BeamcProofs.Sim.MachEv.State World} {pin : EntryPin} {w : Nat → BitVec 64}
    (hc : c < X.cert.contracts.val.length)
    (hk : ∀ x ∈ (X.cert.contracts.val[c]).mach_locs.val, SimpleMean x.2)
    (hfacts : ∀ (hi : c < X.cert.cut.inv.val.length), (X.cert.cut.inv.val[c]).facts.val = [])
    (hlo0 : 0 ≤ X.abi.stack_lo.val)
    (hlocs : ∀ x ∈ (X.cert.contracts.val[c]).mach_locs.val,
      certcheck_mach.path_check.loc_in_stack X.abi x.1 = ok true)
    (hloc : LocHolds (X.cert.contracts.val[c]).mach_locs.val (Reads.ofState σt.m) pin.sp pin.ctx w entryCsr)
    (hP : ∀ u : BeamcCore.Opt.ssa.ValId, Named (X.cert.contracts.val[c]).mach_locs.val u.val →
      ∃ t x, X.f.val_types.val[u.val]? = some t ∧ vals u.val = some x ∧ LaneValue t x ∧
        BeamcProofs.Sim.LaneRepr pin.view t (w u.val) x ∧
        BeamcProofs.SsaSym.Ext.RegIs Es0 (BeamcProofs.SsaSym.Ext.RawId X.f u) (some x) (σs.frame.regs (slot X.entry u)))
    (hmark : Es0.rawMark = X.rawMark)
    (hrg : ∀ ar0 work work1 ar st env rd lits,
      StartRun X.f X.cert X.abi X.bifs c ar0 work work1 ar st env rd lits → Walk.Facts ar →
      ∃ Zn, Region.RegionFacts Zn (cutE X vals σt (X.cert.contracts.val[c]).mach_locs.val w entryCsr pin ar)
        (cutρ X vals σt (X.cert.contracts.val[c]).mach_locs.val w entryCsr pin ar) st ∧
        ZonesIn.ZonesAt X.arch X.mabi X.prog σt Zn)
    (hcr : BeamcProofs.SsaSym.Ext.ConstRegs X.f
      (cutEs vals X.link.literal X.names.names X.rawMark (Named (X.cert.contracts.val[c]).mach_locs.val))
      X.entry σs.frame.regs (cutBlock X c, 0))
    (hlitT : ∀ n x, X.link.literal n = some x → FullVal.TermShape x) :
    ∀ ar0 work work1 ar st env rd lits,
      StartRun X.f X.cert X.abi X.bifs c ar0 work work1 ar st env rd lits → Walk.Facts ar →
      ∃ (Zn : Region.Zones) (Es : Env) (Ew : WEnv) (ρ : Nat → BitVec 64) (φ : Nat → FlagState),
        CohAtE Zn (Reads.ofState σt.m) lits (ar, st) Ew ρ φ ∧ ZonesIn.ZonesAt X.arch X.mabi X.prog σt Zn ∧
        (∀ ps : certcheck_mach.path_check.P, ps.env = env → ps.readable = rd →
          BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena ar) Es X.f X.entry ps
            σs.frame.regs (cutBlock X c, 0)) ∧
        EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es ∧
        (ValLink ar ar Ew Es ∧ VnLane.VnLane Ew.valNode) ∧ Ew.csr = (fun i => some (entryCsr i)) ∧
        Ew.spEntry = pin.sp ∧ Ew.ctx = pin.ctx ∧ Ew.view = pin.view ∧
        (∀ i, Ew.live i → i < ar.nodes.val.length) ∧
        (∀ i, ar.nodes.val.length ≤ i → Ew.valNode i = none) ∧ X.syms.Of Ew := by
  intro ar0 work work1 ar st env rd lits hsr fa
  obtain ⟨es, hslo, hshi⟩ := startRun_words hc hk hfacts hsr
  have hnone : ∀ i ∈ env.val, i = ssa_sym.sym.NONE := resize_none (StartRun.env_eq hsr)
  obtain ⟨hkc, -, -, -, -, -, -, -, -, -, -, v14, -, -, -, -, -, -, -, -, -, -, -, -, h14, hrd, -⟩ := id hsr
  have hrd' := mark_readable_named hk (fun v => by
    rw [BeamcProofs.CertCheck.SegprodGcStub.resize_new_false h14]
    intro h
    have := List.eq_of_mem_replicate (List.mem_of_getElem? h)
    cases this) hrd
  obtain ⟨Zn, hz, hzi⟩ := hrg ar0 work work1 ar st env rd lits hsr fa
  have htyp : EnvTyped X.f (cutEs vals X.link.literal X.names.names X.rawMark
      (Named (X.cert.contracts.val[c]).mach_locs.val)) :=
    cutEs_typed (fun u hu => by
      obtain ⟨t, x, h1, h2, h3, -, -⟩ := hP u hu
      exact ⟨t, x, h1, h2, h3⟩) hlitT
  have hP' : ∀ u, Named (X.cert.contracts.val[c]).mach_locs.val u → ∃ t x, X.f.val_types.val[u]? = some t ∧
      (cutEs vals X.link.literal X.names.names X.rawMark
        (Named (X.cert.contracts.val[c]).mach_locs.val)).val u = some x ∧
      BeamcProofs.Sim.LaneRepr pin.view t (w u) x := by
    rintro u ⟨l, lane, u', hin, rfl⟩
    have hn : Named (X.cert.contracts.val[c]).mach_locs.val u'.val := ⟨l, lane, u', hin, rfl⟩
    obtain ⟨t, x, h1, h2, -, h4, -⟩ := hP u' hn
    exact ⟨t, x, h1, by rw [cutEs_val u' hn]; exact h2, h4⟩
  have coh := start_cohAtE (Zn := Zn) (R := Reads.ofState σt.m) (E := cutBase X vals σt _ entryCsr pin ar)
    (ρ := fun _ => 0) (φ := fun _ => (none, none)) (w := w) (entryCsr := entryCsr)
    (d := (Reads.ofState σt.m).reg X.abi.heap_reg.val) (flv := fun _ => (none, none))
    es fa bootE_opqFree rfl (vnOf_hP hP') hloc (fun _ => rfl) rfl rfl rfl hz (by
      intro x b off0 hx _ _
      obtain ⟨h8, l, m, leaf, disp, c0, hin, hlf, hn, ha, -⟩ := es.mem x hx
      obtain ⟨-, hc0⟩ := hn fa.2.2.1
      have pv := boot_pathVal fa.1 fa.2.1 (E := cutBase X vals σt _ entryCsr pin ar) bootE_opqFree
        (fun _ => 0) (fun _ => (none, none)) w ((Reads.ofState σt.m).reg X.abi.heap_reg.val) (fun _ => (none, none))
        (bootLive (wArena ar) (Named (X.cert.contracts.val[c]).mach_locs.val)) (boot_hv rfl (vnOf_hP hP'))
      have sv := PathValBridge.SumVal.ofPathVal pv fa.2.2.2.1
      have hxb := ha _ ar sv (List.prefix_refl _) fa.2.2.1
      have hli := hlocs (l, m) hin
      cases l with
      | Reg r => cases hlf
      | Slot off =>
        cases hlf
        have hcw : ρb (wArena ar) (cutBase X vals σt _ entryCsr pin ar) (fun _ => 0) (fun _ => (none, none)) w
            ((Reads.ofState σt.m).reg X.abi.heap_reg.val) (fun _ => (none, none)) c0.val = pin.sp :=
          pv.spEntry c0.val (by simp only [wArena, List.getElem?_map, hc0, Option.map_some]; rfl)
        unfold certcheck_mach.path_check.loc_in_stack at hli
        have h1g : (UScalar.hcast .I64 mach_verify.cert.STACK_GUARD).val = 18544 := by
          rw [UScalar.hcast_val_eq]; decide +kernel
        obtain ⟨g, hg, hgv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
          (IScalar.add_spec (x := UScalar.hcast .I64 mach_verify.cert.STACK_GUARD) (y := 16#i64)
            (by scalar_tac) (by scalar_tac))
        have hgv' : g.val = 18560 := by rw [hgv, h1g]; rfl
        have hg_ok : UScalar.hcast .I64 mach_verify.cert.STACK_GUARD + 16#i64 = ok g := by
          simpa [lift, bind_ok] using hg
        let lo : Std.I64 := if X.abi.stack_lo < g then X.abi.stack_lo else g
        have hmin_ge : 0 ≤ lo.val := by
          change 0 ≤ (if X.abi.stack_lo < g then X.abi.stack_lo else g).val
          split
          · exact hlo0
          · omega
        have hmin_le : lo.val ≤ 18560 := by
          change (if X.abi.stack_lo < g then X.abi.stack_lo else g).val ≤ 18560
          split
          · rename_i hlt
            exact le_of_lt (show X.abi.stack_lo.val < g.val from hlt) |> fun h => by omega
          · omega
        have hlo_ne : lo.val ≠ IScalar.min .I64 := by
          rw [IScalar.min_def]; simp only [IScalarTy.I64_numBits_eq]; omega
        obtain ⟨nl, hneg, hnlv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp (IScalar.neg_step lo hlo_ne)
        have hli' : (if (IScalar.cast .I64 off : I64) ≥ nl then
            core.num.I64.saturating_add (IScalar.cast .I64 off) 8#i64 ≤ X.abi.stack_hi else false) = true := by
          have hlo_ok : (if X.abi.stack_lo < g then ok X.abi.stack_lo else ok g) = ok lo := by
            dsimp only [lo]; split <;> rfl
          simp only [hg_ok, lift, bind_ok] at hli
          rw [hlo_ok, bind_ok] at hli
          change (do let i1 ← IScalar.neg lo; _) = ok true at hli
          rw [hneg] at hli
          simpa [lift, bind_ok] using hli
        split at hli'
        · rename_i hge
          have hle : core.num.I64.saturating_add (IScalar.cast .I64 off) 8#i64 ≤ X.abi.stack_hi :=
            by simpa using hli'
          have h8c : (UScalar.hcast .I64 (8#u8 : U8) : I64) = 8#i64 := by
            apply IScalar.eq_of_val_eq
            rw [UScalar.hcast_val_eq]; decide +kernel
          have hsw : BeamcProofs.CertCheck.Region.StackWord (IScalar.cast .I64 off) 8#u8 st := by
            refine ⟨g, nl, by simpa [lift, bind_ok] using hg_ok,
              by rw [hslo]; exact hneg, ?_, ?_⟩
            · show nl.val ≤ (IScalar.cast .I64 off).val
              exact hge
            · simpa [hshi, h8c] using hle
          have hst := hz.stack (IScalar.cast .I64 off) 8#u8 (by decide) hsw
          have hdisp : (IScalar.hcast .U64 (IScalar.cast .I64 off) : U64).bv = (IScalar.cast .I64 off : I64).bv := by
            apply BitVec.eq_of_toNat_eq; simp
          rw [hxb, hcw, hdisp, h8]
          exact ⟨hst.1, .inl hst.2⟩
        · simp at hli'
      | CtxWord off =>
        cases hlf
        have hcw : ρb (wArena ar) (cutBase X vals σt _ entryCsr pin ar) (fun _ => 0) (fun _ => (none, none)) w
            ((Reads.ofState σt.m).reg X.abi.heap_reg.val) (fun _ => (none, none)) c0.val = pin.ctx :=
          pv.ctx c0.val (by simp only [wArena, List.getElem?_map, hc0, Option.map_some]; rfl)
        unfold certcheck_mach.path_check.loc_in_stack at hli
        simp only [lift, bind_ok] at hli
        have hct := hz.ctx (UScalar.hcast .I64 off) hli
        have hdisp : (UScalar.cast .U64 off : U64).bv = (UScalar.hcast .I64 off : I64).bv := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [hxb, hcw, hdisp, h8]
        exact ⟨hct.1, .inr hct.2⟩)
  refine ⟨Zn, cutEs vals X.link.literal X.names.names X.rawMark _, _, _, _, coh, hzi, ?_, htyp, rfl,
    ⟨rfl, fun _ => rfl, rfl⟩, ⟨boot_valLink (by rfl), VnLane.vnLane_boot (VnLane.vnLane_vnOf htyp)⟩, Eb_csr rfl, rfl, rfl,
    rfl, ?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro p he hr
    refine cut_src (by rw [he]; exact hnone) (by rw [hr]; exact hrd') (fun v hv => ?_) hcr
    obtain ⟨t, x, -, h2, -, -, h5⟩ := hP v hv
    rw [h2]
    unfold BeamcProofs.SsaSym.Ext.RegIs at h5 ⊢
    rw [hmark] at h5
    exact h5
  · rintro i ⟨v, hv, -⟩
    simpa [wArena] using (List.getElem?_eq_some_iff.mp hv).1
  · intro i hi
    show bootValNode (wArena ar) _ i = none
    unfold bootValNode
    rw [List.getElem?_eq_none (by simpa [wArena] using hi)]

end BeamcProofs.CertCheck.StartCoh

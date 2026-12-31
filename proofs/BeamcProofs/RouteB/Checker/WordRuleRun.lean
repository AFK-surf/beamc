import BeamcProofs.RouteB.Checker.TypeSet
import BeamcProofs.RouteB.Checker.RunPremise
import BeamcProofs.RouteB.Checker.TypeSetRunOf

/-!
# What a src decision rests on, per run (DECIDE-SOUND; B3)

`justifies` accepts a src decision through a word rule (`word_rule`) or through a DERIVE replay
(`derive_decision`). Both conclude `CondIs`. This file fixes what each may assume about the run,
in terms of the walk record `ps` and the literal's epoch `ep`:

* `TermCmpRun` (`RunPremise.lean`): a resolved comparison an epoch literal reads holds a word with
  `beamrt_bif_cmp`'s contract. Read by `W_TERM_CMP` and by the replay's `AX_TERMCMP`.
* `RunFacts`: the epoch's facts beyond `RuleSound`'s own premises.
* `DecidedTrue` (`RunPremise.lean`): the src decisions already recorded are true. Read by the replay
  only.
* `EntriesOk`: every recorded target literal of the epoch is true, live and has its side facts.
  Read by the replay only, whose `Γ.lits` is every `ps.lit_at` entry of the epoch.
-/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)

/-- A per-run premise of a decision: it may read the environment, the walk record and the epoch. -/
abbrev RunPremise : Type :=
  BeamcProofs.SsaSym.Env → certcheck_mach.path_check.P → Std.U32 →
    BeamcCore.Opt.ssa_sym.sym.Arena → WEnv → (Nat → BitVec 64) → Prop

/-- A path valuation reads no epoch number. -/
theorem pathVal_epoch {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal A E ρ) (e : Nat) :
    PathVal A { E with epoch := e } ρ :=
  ⟨pv.value, pv.imm, pv.fresh, pv.spEntry, pv.ctx, pv.csr, pv.callRet, pv.callExc, pv.literal, pv.xentry, pv.xret,
    pv.primDesc, pv.add, pv.sub, pv.band, pv.bor, pv.bxor, pv.mul, pv.shift, pv.load, pv.setCC, pv.opaqueOp,
    pv.loadNarrow⟩

/-- **The epoch's facts a decision reads beyond `RuleSound`'s own premises.** -/
structure RunFacts (V : BeamcProofs.SsaSym.Env) (ps : certcheck_mach.path_check.P) (ep : Std.U32)
    (T : BeamcCore.Opt.ssa_sym.sym.Arena) (E : WEnv) (ρ : Nat → BitVec 64) : Prop where
  /-- The view agrees with the epoch's memory (`typeSetRun_of_viewMem`). -/
  view : TypeSetRun T E ρ
  /-- The comparisons since the last collection. -/
  cmp : ∀ floor, certcheck_mach.path_check.gc_floor (alloc.vec.Vec.deref ps.gc_epochs) ep = ok floor →
    TermCmpRun V.names ps floor ep T E ρ
  /-- The epoch's alive leaves are live (`AliveLive`). -/
  alive : ∀ alv, certcheck_mach.path_check.alive_at ps ep = ok alv → ∀ u ∈ alv.val, E.live u.val
  /-- LIT-NONIMM: a literal-pool word is a list or boxed pointer, never an immediate
  (`EnvSide.ptr`). Read by `term_eq_fast_rule`. -/
  lit : ∀ (i : Nat) (n : Std.U32), (wArena T)[i]? = some (.Literal n) → ρ i &&& 3#64 ≠ 3#64
  /-- The epochs since the last collection (BIFCMP-EPOCH-CARRY): the memory of each holds the view too, so
  the epoch's operands may be expanded over its loads. -/
  carry : ∀ floor, certcheck_mach.path_check.gc_floor (alloc.vec.Vec.deref ps.gc_epochs) ep = ok floor →
    ∀ y : Std.U32, floor.val ≤ y.val → y.val ≤ ep.val → ∀ now, certcheck_mach.path_check.lits_at ps ep = ok now →
      ∀ (f : BeamcCore.Opt.ssa.SsaFunction) (alive : Slice Std.U32),
        Wexpand.WexpandSideAt f V { E with epoch := y.val } ρ T now alive y
  /-- Every entry of `ps.lit_tuples` describes a tuple literal in `V.literal` with immediate element words. -/
  litTuples : LitTuplesOk V ps
  /-- A live `Node.Val` produced by an admitted `PrimResult::Query` `B_PRIM` barrier has lane `.Bool`. -/
  primBool : PrimBoolRun ps ep T E

/-- **`RunFacts` from what `Ok` carries of the epoch**: `EnvSide`, `AliveLive`, the comparisons'
contract, and the arena's literals linked (`LitsIn`). -/
theorem RunFacts.of_epoch {S : Nat → Prop} {V : BeamcProofs.SsaSym.Env}
    {ps : certcheck_mach.path_check.P} {ep : Std.U32} {T : BeamcCore.Opt.ssa_sym.sym.Arena}
    {E : WEnv} {ρ : Nat → BitVec 64} (hp : PathVal (wArena T) E ρ) (es : EnvSide S V E)
    (al : AliveLive T ps ep E)
    (lin : ∀ (i : Nat) (n : Std.U32), T.nodes.val[i]? = some (.Literal n) → S n.val)
    (cmp : ∀ floor,
      certcheck_mach.path_check.gc_floor (alloc.vec.Vec.deref ps.gc_epochs) ep = ok floor →
      TermCmpRun V.names ps floor ep T E ρ)
    (litTuples : LitTuplesOk V ps)
    (carry : ∀ floor, certcheck_mach.path_check.gc_floor (alloc.vec.Vec.deref ps.gc_epochs) ep = ok floor →
      ∀ y : Std.U32, floor.val ≤ y.val → y.val ≤ ep.val → ∀ now, certcheck_mach.path_check.lits_at ps ep = ok now →
        ∀ (f : BeamcCore.Opt.ssa.SsaFunction) (alive : Slice Std.U32),
          Wexpand.WexpandSideAt f V { E with epoch := y.val } ρ T now alive y)
    (primBool : PrimBoolRun ps ep T E) : RunFacts V ps ep T E ρ where
  carry := carry
  litTuples := litTuples
  primBool := primBool
  view := typeSetRun_of_viewMem es.view
  cmp := cmp
  alive alv h u hu := (al alv h u hu).1
  lit i n hn := by
    have hT : T.nodes.val[i]? = some (.Literal n) := by
      simp only [wArena, List.getElem?_map, Option.map_eq_some_iff] at hn
      obtain ⟨m, hm, e⟩ := hn
      rw [hm]
      have em : m = .Literal n := by
        cases m <;>
          simp [BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
            BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted] at e
        case Literal k => rw [e]
        case Opaque k a b => exfalso; revert e; split_ifs <;> simp
      rw [em]
    obtain ⟨w, hw, ne⟩ := es.ptr n.val (lin i n hT)
    have e := hp.literal i n hn
    simp only [u] at e
    rw [hw, Option.some.injEq] at e
    rw [← e]; exact ne

/-- `RuleSound` for one run under a per-run premise that may read `V`, `ps` and `ep`, for a literal
the walk recorded in the epoch (`lit_ep_mem`). -/
def RuleSoundRun (Side : SideT) (r : Std.U16) (X : RunPremise) : Prop :=
  ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : certcheck_mach.path_check.P)
    (pre : certcheck_word.Lits) (cond lit : Std.U32) (holds pol : Bool) (ep : Std.U32)
    (work : Std.U64) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena) (work' : Std.U64)
    (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env) (E : WEnv)
    (ρ : Nat → BitVec 64),
    certcheck_mach.path_check.word_rule ar ps pre r cond holds lit pol ep work
      = ok (true, ar', work') →
    ar'.overflow = false →
    EpochLit ps ep lit →
    PathVal (wArena ar') E ρ →
    E.epoch = ep.val →
    ValSem f V ar' E →
    LitsTrue ρ pre →
    (∀ now, certcheck_mach.path_check.lits_at ps ep = ok now → LitsTrue ρ now) →
    LitTrue ρ lit.val pol →
    (E.valNode cond.val).isSome →
    LiveSub E ar' lit → LitsLive E ar' pre →
    (∀ now, certcheck_mach.path_check.lits_at ps ep = ok now → LitsLive E ar' now) →
    ArenaWF ar' →
    (∀ alv, certcheck_mach.path_check.alive_at ps ep = ok alv →
      ∀ now, certcheck_mach.path_check.lits_at ps ep = ok now →
      Side f V E ρ ar' now (alloc.vec.Vec.deref alv) ep) →
    (∀ alv, certcheck_mach.path_check.alive_at ps ep = ok alv →
      Side f V E ρ ar' pre (alloc.vec.Vec.deref alv) ep) →
    X V ps ep ar' E ρ →
    CondIs E cond.val holds

/-- A rule sound under a premise on the arena and valuation is sound under a stronger run premise. -/
theorem RuleSoundIf.toRun {Side : SideT} {r : Std.U16}
    {X : BeamcCore.Opt.ssa_sym.sym.Arena → WEnv → (Nat → BitVec 64) → Prop} {Y : RunPremise}
    (h : RuleSoundIf Side r X) (hxy : ∀ V ps ep T E ρ, Y V ps ep T E ρ → X T E ρ) :
    RuleSoundRun Side r Y :=
  fun ar ps pre cond lit holds pol ep work ar' work' f V E ρ h1 h2 _ h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hy =>
    h ar ps pre cond lit holds pol ep work ar' work' f V E ρ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      (hxy V ps ep ar' E ρ hy)

/-- A rule sound for every run is sound under any run premise. -/
theorem RuleSound.toRun {Side : SideT} {r : Std.U16} {Y : RunPremise} (h : RuleSound Side r) :
    RuleSoundRun Side r Y :=
  RuleSoundIf.toRun (X := fun _ _ _ => True) h.toIf fun _ _ _ _ _ _ _ => trivial

/-- **Every word rule under `RunFacts`**, from the nine handled codes' soundness (and `W_LIT_SAME`'s, which needs none). -/
theorem word_rule_sound_ofRun {Side : SideT}
    (s1 : RuleSound Side certcheck_word.W_TERM_ADD) (s6 : RuleSound Side certcheck_word.W_I64_CMP)
    (s11 : RuleSoundRun Side certcheck_word.W_EXACT_EQ_IMM RunFacts) (s18 : RuleSound Side certcheck_word.W_UNBOX)
    (s20 : RuleSound Side certcheck_word.W_TERM_ORDER) (s23 : RuleSound Side certcheck_word.W_I64_ARITH)
    (s26 : RuleSoundRun Side certcheck_word.W_HDR_ARITY RunFacts)
    (s27 : RuleSoundIf Side certcheck_word.W_TYPE_SET TypeSetRun)
    (s28 : RuleSoundRun Side certcheck_word.W_TERM_CMP RunFacts)
    (s30 : RuleSoundRun Side certcheck_word.W_PRIM_BOOL RunFacts)
    (s31 : RuleSoundRun Side certcheck_word.W_FUN_ARITY RunFacts) (r : Std.U16) :
    RuleSoundRun Side r RunFacts := by
  obtain ⟨c1, c6, c11, c18, c20, c23, c26, c27, c28⟩ := W_codes
  have c30 : certcheck_word.W_PRIM_BOOL = 30#u16 := by unfold certcheck_word.W_PRIM_BOOL; rfl
  have c31 : certcheck_word.W_FUN_ARITY = 31#u16 := by unfold certcheck_word.W_FUN_ARITY; rfl
  by_cases hr : r ∈ handled
  · simp only [handled, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [← c1]; exact s1.toRun
    · rw [← c6]; exact s6.toRun
    · rw [← c11]; exact s11
    · rw [← c18]; exact s18.toRun
    · rw [← c20]; exact s20.toRun
    · rw [← c23]; exact s23.toRun
    · rw [← c26]; exact s26
    · rw [← c27]; exact s27.toRun fun _ _ _ _ _ _ h => h.view
    · rw [← c28]; exact s28
    · rw [← W_LIT_SAME_eq]; exact rule_sound_W_LIT_SAME.toRun
    · rw [← c30]; exact s30
    · rw [← c31]; exact s31
  · intro ar ps pre cond lit holds pol ep work ar' work' f V E ρ h
    exact (word_rule_unhandled hr h).elim

/-! ## The DERIVE branch -/

/-- **Every recorded target literal of the epoch** is true and live, with the side facts, over
every entry of `ps.lit_at` (`lit_ep_of` gives only the last entry of a step): `EpochOk`'s own clause
for the recorded literals (F-A). -/
def EntriesOk (Side : SideT) (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env)
    (E : WEnv) (ρ : Nat → BitVec 64) (T : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ps : certcheck_mach.path_check.P) (ep : Std.U32) : Prop :=
  ∀ pre : certcheck_word.Lits, (∀ p ∈ pre.v.val, ∃ step, (step, p.1, p.2, ep) ∈ ps.lit_at.val) →
    LitsTrue ρ pre ∧ LitsLive E T pre ∧ ∀ alive, Side f V E ρ T pre alive ep

/-- **What an accepted DERIVE decision gives.** -/
def DeriveSoundThm (Side : SideT) : Prop :=
  ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : certcheck_mach.path_check.P)
    (px : BeamcCore.Opt.certfmt.PathExt) (step first count cond : Std.U32) (holds : Bool)
    (work : Std.U64) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena) (work' : Std.U64)
    (lit : Std.U32) (pol : Bool) (ep : Std.U32)
    (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env) (E : WEnv)
    (ρ : Nat → BitVec 64),
    certcheck_mach.path_check.derive_decision ar ps px step first count cond holds work
      = ok (true, ar', work') →
    ar'.overflow = false →
    certcheck_mach.path_check.lit_ep_of ps step = ok (some (lit, pol, ep)) →
    PathVal (wArena ar') E ρ →
    E.epoch = ep.val →
    ValSem f V ar' E →
    EntriesOk Side f V E ρ ar' ps ep →
    ArenaWF ar' →
    (E.valNode cond.val).isSome →
    DecidedTrue V ar' ps →
    RunFacts V ps ep ar' E ρ →
    CondIs E cond.val holds

end BeamcProofs.RouteB.Cut.Word

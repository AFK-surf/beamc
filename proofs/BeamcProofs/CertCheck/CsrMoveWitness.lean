import BeamcProofs.CertCheck.BootMax
import BeamcProofs.CertCheck.SlotAddrNoVal
import BeamcProofs.CertCheck.GcMachProd
import BeamcProofs.CertCheck.SegprodGcInline
import BeamcProofs.CertCheck.CsrHomesOk

/-!
# Witness: a collection moves a caller's register root (CSR-PHYSREG-ROOT)

The caller keeps a list cell in `rbx` across the call; the callee saved `rbx` in its frame and
collects. Before the collection the save slot holds the old address (`old`), after it the new one
(`new`): the collector moved the cell. The checker's `apply_gc` accepts, carrying the home slot
with the leaf `Csr(rbx)` (`gc_run`, evaluated), and the walk goes on: `CohAtP` holds after the
collection at the frame whose entry word of `rbx` is `new` (`caller_root_moves`), through
`gcMach_of_site` and `cohAtP_applyGc_pin`. With the entry words kept, as before this change, the
state after has no coherent valuation (`old_frame_fails`): its save slot holds `new`.

`rbp` and `r12` hold their entry words in place, so each callee-saved register's `Csr` leaf has a
home at the collection (`csr_homes_ok`): `rbx` in its slot, the other two in registers. Both
branches of `CsrSite` have an instance; only the slot's word moves.

A hand-written checker state (the interned nodes of one save slot and two registers) on `Reads`; it
exercises the collection lemmas, not a machine row. The callee's own root list is empty and the
move function of
`GcSite.move` is `id`: the example does not show the slot's word moving by that function, only that
the entry word follows the slot. The cut walk's `InvBody` needs the entry words per epoch
(LV's half).
-/

namespace BeamcProofs.CertCheck.CsrMoveWitness

open Aeneas Aeneas.Std Result BeamcCore.CertCheck beamc_core
open scoped BeamcProofs.CertCheck.Eval
open BeamcProofs.CertCheck.Witness (vec none32)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh BeamcProofs.CertCheck.Walk BeamcProofs.CertCheck.WalkGcStep
open BeamcProofs.CertCheck.GcMachProd
open BeamcProofs.CertCheck.HomesSp (SpTerm spTerm_of_node spTerm_stable)
open BeamcProofs.CertCheck.EvalStable (kidsW)

set_option maxRecDepth 131072
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 20000000

/-- `SpEntry`, `Imm 16`, `SpEntry + 16` (the save slot's address), `Csr(rbx)`, `Csr(rbp)`,
`Csr(r12)`, with the hash table `intern` builds for them. -/
def ar : Arena where
  nodes := vec [.SpEntry, .Imm 16#u64, .Add 0#u32 1#u32, .Csr 3#u8, .Csr 5#u8, .Csr 12#u8]
  table := vec [3#u32, 5#u32, none32, 2#u32, 0#u32, none32, 4#u32, 1#u32, none32, none32, none32,
    none32, none32, none32, none32, none32]
  fresh := 0#u32
  overflow := false

/-- Inside the frame: `rbx`'s home is the save slot, which holds its entry word;
`rbp` and `r12` still hold theirs. `past`: the epochs a collection closed. -/
def st (ep : U32) (past : alloc.vec.Vec certcheck_mach.Past := vec []) : Coh.MState where
  regs := vec [(5#u32, 4#u32), (12#u32, 5#u32)]
  flags := none32
  mem := vec [(2#u32, 8#u8, 3#u32)]
  epoch := ep
  epoch_regs := vec [(5#u32, 4#u32), (12#u32, 5#u32)]
  stack_lo := 0#i64
  stack_hi := 0#i64
  terms := vec []
  unboxed := vec []
  raw := vec []
  tags := vec []
  ctx_slots := vec []
  ctx_rem_bounds := vec []
  sizes := vec []
  heap_reg := none32
  heap0 := none32
  room := 0#i64
  csr_homes := vec [(3#u32, 2#u32)]
  mem_facts := 1#usize
  moved := vec []
  past := past

/-- The state after the collection, which records the end of the epoch it closed (MOVED-OK): the
save slot's word and no heap region. -/
abbrev stAfter : Coh.MState :=
  st 1#u32 (vec [{ epoch := 0#u32, mem := vec [(2#u32, 8#u8, 3#u32)], heap := none32, heap0 := none32, room := 0#i64 }])

def noLocs : Slice opt_verify.seg.Loc := Slice.from [] (by scalar_tac)

/-- **The checker accepts the collection** and carries the home slot with `Csr(rbx)`. -/
theorem gc_run : certcheck_mach.apply_gc ar (st 0#u32) noLocs noLocs 0#u32 true =
    ok (true, ar, stAfter) := by
  certcheck_eval

/-- **CSR-HOMES-HELD here**: the accepted collection's base meets `CsrHomesHeld`, the premise of
`savedKeep_of_row`, with `rbp` bound (the premise is not vacuous). -/
theorem homes_held (R : Reads) (lits : certcheck_word.Lits) :
    ∃ saved ar1 st1 ar2 st2,
      BeamcProofs.CertCheck.ApplyGcSpec.GcOut R lits ar (st 0#u32) noLocs noLocs 0#u32 true saved
        ar1 st1 ar2 st2 ar stAfter ∧
      BeamcProofs.CertCheck.CsrSiteMach.CsrHomesHeld BeamcProofs.Sim.MachEv.Arch.x86 ar1 st1 true ∧
      RegHolds st1 5 4 := by
  obtain ⟨saved, ar1, st1, ar2, st2, out⟩ :=
    BeamcProofs.CertCheck.ApplyGcSpec.apply_gc_spec (lits := lits) R gc_run
  refine ⟨saved, ar1, st1, ar2, st2, out,
    BeamcProofs.CertCheck.CsrHomesOk.csrHomesHeld_applyGc gc_run out ?_, ?_⟩
  · simp [st, vec, BeamcProofs.CertCheck.RegFile.Sorted]
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, ch, -⟩ := out
    exact ch.1.2.1 5 4 ⟨(5#u32, 4#u32), by simp [st, vec], rfl, rfl⟩

/-- The caller's list cell before and after the collection. -/
def old : BitVec 64 := 0x1111111111111111#64
def new : BitVec 64 := 0x2121212121212121#64

/-- The machine memories (the save slot holds `old`, then `new`). -/
def m0 : BeamcProofs.Sim.Memory := fun _ => 0x11#8
def m1 : BeamcProofs.Sim.Memory := fun _ => 0x21#8

theorem read_m0 (p : BitVec 64) : m0.read64 p = old := by
  unfold BeamcProofs.Sim.Memory.read64 m0 old
  decide
theorem read_m1 (p : BitVec 64) : m1.read64 p = new := by
  unfold BeamcProofs.Sim.Memory.read64 m1 new
  decide

theorem none_eq : none32 = ssa_sym.sym.NONE := by unfold ssa_sym.sym.NONE; rfl

def rd (m : BeamcProofs.Sim.Memory) : Reads := ⟨fun _ => new, m, none, none, none⟩

/-- The entry words: `rbx`'s is the caller's cell. -/
def c0 (k : Nat) : BitVec 64 := if k = 3 then old else new
def c1 (_ : Nat) : BitVec 64 := new

def view : BeamcProofs.Sim.HeapView := ⟨fun _ => none, fun _ => none, .empty⟩

def ma : Openings := ⟨fun e => if e = 0 then some m0 else some m1, fun _ => view⟩

def E : WEnv where
  valNode := fun _ => none
  view := view
  epoch := 0
  memAt := ma
  spEntry := 0x1000#64
  ctx := 0x10000#64
  csr := fun k => some (c0 k)
  fresh := fun _ => none
  callRet := fun _ _ => none
  callExc := fun _ => none
  literal := fun _ => none
  xentry := fun _ => none
  xret := 0
  primDesc := fun _ => none
  opaqueOp := fun _ _ _ => none

def ρ : Nat → BitVec 64
  | 0 => 0x1000#64
  | 1 => 16#64
  | 2 => 0x1010#64
  | 3 => old
  | _ => new

def φ (_ : Nat) : FlagState := (none, some (.add 0x1000#64 16#64))

def lits : certcheck_word.Lits := ⟨vec []⟩

theorem w_ar : wArena ar =
    [.SpEntry, .Imm 16#u64, .Add 0#u32 1#u32, .Csr 3#u8, .Csr 5#u8, .Csr 12#u8] := rfl

theorem w_cases {i : Nat} {w : WNode} (h : (wArena ar)[i]? = some w) :
    (i = 0 ∧ w = .SpEntry) ∨ (i = 1 ∧ w = .Imm 16#u64) ∨ (i = 2 ∧ w = .Add 0#u32 1#u32) ∨
      (i = 3 ∧ w = .Csr 3#u8) ∨ (i = 4 ∧ w = .Csr 5#u8) ∨ (i = 5 ∧ w = .Csr 12#u8) := by
  rw [w_ar] at h
  rcases i with _ | _ | _ | _ | _ | _ | i <;> simp_all

theorem noVal {i : Nat} {w : WNode} (h : (wArena ar)[i]? = some w) : isValueNode w = false := by
  rcases w_cases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

theorem pathVal : PathVal (wArena ar) E ρ := by
  constructor
  · intro i hl hv
    cases h : (wArena ar)[i]? with
    | none => rw [h] at hv; cases hv
    | some w => rw [h] at hv; simp [noVal h] at hv
  all_goals
    intros
    first
    | (rename_i h; rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ |
          ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e <;> rfl)
    | (rename_i h _; rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ |
          ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e)
    | (rename_i h _ _; rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ |
          ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e)
    | (rename_i h _ _ _ _; rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ |
          ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e)

theorem flagsVal : FlagsVal (wArena ar) ρ φ := by
  constructor
  · intro fl p q h
    rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ |
        ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e
  · intro fl p q h
    rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ |
        ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e
    rfl
  · intro fl p q h
    rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ |
        ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e
  · intro i k ci fl c cond h
    rcases w_cases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ |
        ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> cases e

theorem facts : Facts ar := by
  refine ⟨?_, ?_, rfl, by simp [ar, vec], ?_⟩
  · intro i w h
    rcases w_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [u]
  · intro i j k h _
    rcases w_cases h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
  · intro i o a b
    have hn : ar.nodes.val =
        [.SpEntry, .Imm 16#u64, .Add 0#u32 1#u32, .Csr 3#u8, .Csr 5#u8, .Csr 12#u8] := rfl
    rw [hn]
    rcases i with _ | _ | _ | _ | _ | _ | i <;> simp

theorem mem_regs {ep : U32} {ps : alloc.vec.Vec certcheck_mach.Past} {e : U32 × U32}
    (h : e ∈ (st ep ps).regs.val) :
    e = (5#u32, 4#u32) ∨ e = (12#u32, 5#u32) := by simpa [st, vec] using h

theorem inArena (ep : U32) (ps : alloc.vec.Vec certcheck_mach.Past := vec []) :
    InArena (ar, st ep ps) := by
  refine ⟨⟨by simp [BeamcProofs.CertCheck.RegFile.Sorted, st, vec], ?_, .inl none_eq⟩, ?_,
    ⟨fun h => absurd h (show ¬ (0#i64 : I64) > 0#i64 by decide), ?_⟩⟩
  · rintro r x ⟨e, he, -, rfl⟩
    rcases mem_regs he with rfl | rfl <;> simp [ar, vec]
  · intro e he
    have : e = (2#u32, 8#u8, 3#u32) := by simpa [st, vec] using he
    subst this
    simp [ar, vec]
  · intro t ht; cases ht

/-- **Before the collection**: the walk's state is coherent, `rbx`'s entry word the old address. -/
theorem before {Zn : BeamcProofs.CertCheck.Region.Zones}
    (hz : BeamcProofs.CertCheck.Region.RegionFacts Zn E ρ (st 0#u32)) :
    CohAtP (Frame c0 0x1000#64 0x10000#64) Zn (rd m0) view (fun _ _ => none) ma (fun _ => none)
      (fun _ => none) lits (ar, st 0#u32) := by
  obtain ⟨b1, b2, b3⟩ := inArena 0#u32
  have hmem : (st 0#u32).mem.val = [(2#u32, 8#u8, 3#u32)] := rfl
  refine ⟨b1, b2, b3, fun p hp => (by cases hp), E, ρ, φ,
    ⟨pathVal, flagsVal, ⟨?_, fun h => absurd rfl h, ⟨m0, rfl, ?_⟩, ⟨by simp [st, vec], ?_⟩, rfl⟩, rfl,
      by simp [ar, vec], ?_, hz⟩, fun _ _ _ _ => rfl, ?_, fun p hp => (by cases hp),
    fun p hp => (by cases hp), BeamcProofs.Sim.HeapView.Le.refl _, ⟨?_, fun _ _ _ _ => rfl⟩, rfl, rfl,
    rfl, fun x w h => (by cases h), rfl, rfl, rfl⟩
  · rintro r x ⟨e, he, -, rfl⟩
    rcases mem_regs he with rfl | rfl <;> rfl
  · refine (BeamcProofs.CertCheck.Collect.applyWrites_fixed _ _ _ fun e he => ?_).symm
    have : e = (2#u32, 8#u8, 3#u32) := by simpa [st, vec] using he
    subst this; exact read_m0 _
  · intro M hM j hj _
    cases (Option.some.inj hM : m0 = M)
    have hj0 : j = 0 := by rw [hmem] at hj; simpa using hj
    subst hj0
    exact read_m0 _
  · intro e he
    have : e = (2#u32, 8#u8, 3#u32) := by simpa [st, vec] using he
    subst this; rfl
  · -- no value node is in the arena, so the cover is met by growth: the slot's nodes are leaves
    intro x hx T gT noT smT wfT y hy hv
    exfalso
    have preT := wArena_prefix gT.1
    have back : ∀ y, BeamcProofs.CertCheck.Live.Reaches (wArena T) x y → y < 6 := by
      have hx6 : x < 6 := by
        rcases hx with (⟨e, he, rfl⟩ | ⟨e, he, h⟩ | ⟨e, he, -⟩ | ⟨e, he, rfl⟩ | ⟨e, he, -⟩) | ⟨h, -⟩
        · rcases mem_regs he with rfl | rfl <;> decide
        · have : e = (2#u32, 8#u8, 3#u32) := by simpa [st, vec] using he
          subst this
          rcases h with rfl | rfl <;> decide
        · cases he
        · rcases mem_regs (ep := 0#u32) (ps := vec []) he with rfl | rfl <;> decide
        · cases he
        · exact absurd none_eq h
      intro y hy
      induction hy with
      | refl => exact hx6
      | tail _ k ih =>
        rename_i b c _
        obtain ⟨w, hw, -, kk, hk, rfl⟩ := k
        have hb : (wArena ar)[b]? = some w := by
          rw [← BeamcProofs.CertCheck.Extend.old_at preT (by rw [w_ar]; exact ih)]; exact hw
        rcases w_cases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
          simp [kidsW] at hk
        rcases hk with rfl | rfl <;> decide
    have h6 := back y hy
    cases h : (wArena T)[y]? with
    | none => rw [h] at hv; cases hv
    | some w =>
      rw [h] at hv
      have hw : (wArena ar)[y]? = some w := by
        rw [← BeamcProofs.CertCheck.Extend.old_at preT (by rw [w_ar]; exact h6)]; exact h
      simp [noVal hw] at hv
  · intro i k a b e n x h
    rcases w_cases h with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> cases e

theorem home_sp : ∀ r a, (r, a) ∈ (st 0#u32).csr_homes.val → SpTerm (wArena ar) a.val := by
  intro r a hm
  have : (r, a) = (3#u32, 2#u32) := by simpa [st, vec] using hm
  cases this
  have h0 : SpTerm (wArena ar) 0 := spTerm_of_node (w := .SpEntry) rfl rfl (by simp [kidsW])
  have h1 : SpTerm (wArena ar) 1 := spTerm_of_node (w := .Imm 16#u64) rfl rfl (by simp [kidsW])
  refine spTerm_of_node (w := .Add 0#u32 1#u32) rfl rfl ?_
  intro k hk
  simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact h0
  · exact h1

/-- **The machine half**, by `gcMach_of_site`: the event moved the word in `rbx`'s save slot, the
entry words after it are `c1`. -/
theorem prem (Zn : BeamcProofs.CertCheck.Region.Zones) :
    GcPremPin Zn Zn (rd m0) (rd m1) view view ma (fun _ => none) (fun _ => none) lits ar (st 0#u32)
      noLocs noLocs 0#u32 true ar stAfter (Frame c0 0x1000#64 0x10000#64)
      (Frame c1 0x1000#64 0x10000#64) := by
  have hs : HomesStable ar (st 0#u32) := fun r a hm => spTerm_stable (home_sp r a hm)
  refine ⟨fun ad w hm => (by cases hm), hs, fun saved ar1 st1 ar2 st2 out => ⟨?_, fun h => ?_⟩⟩
  swap
  · intro h0
    exact absurd h0 (by decide)
  have out' := out
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, rfl, -, ch, hep1, -, -, -, -, -, -, hT, -, -, -, hep, -⟩ :=
    out'
  have step := ch.1
  have homes1 : HomesStable ar1 st1 :=
    homesStable_step (a := (ar, st 0#u32)) (b := (ar1, st1)) step hs
  have terms1 : st1.terms = (st 0#u32).terms := by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := step; exact h
  have homesSp : ∀ r a, (r, a) ∈ st1.csr_homes.val → SpTerm (wArena ar1) a.val := by
    intro r a hm
    rw [BeamcProofs.CertCheck.ApplyGcMem.Step.homes step] at hm
    exact (home_sp r a hm).up (wArena_prefix step.1.1)
  refine gcMach_of_site (csrW := c1) (pin := _) out (fun ad w hm => by cases hm) homes1
    (fun ad w hm => by cases hm) (fun p hp => by cases hp) ?_ ?_
    (BeamcProofs.CertCheck.SlotAddrNoVal.addrNoVal_of_out out homesSp) ?_ ?_
  · intro E ρ φ _ _ evn
    exact ⟨fun _ _ _ _ t v h => (by rw [evn] at h; cases h),
      fun _ _ _ t v h => (by rw [evn] at h; cases h)⟩
  · rintro E ρ φ _ _ evn i w _ _ ⟨-, v, h⟩
    rw [evn] at h; cases h
  · refine ⟨?_, rfl⟩
    show ma ep.val = some m1
    have : ep.val = 1 := by rw [hep, hep1]; rfl
    rw [this]; rfl
  · refine ⟨fun E ρ φ _ hf _ _ _ le => ⟨id, view, rfl,
      ⟨rfl, hf.2.1, hf.2.2⟩, (fun h => by cases h), fun _ _ => rfl,
      fun _ _ => ⟨fun _ => rfl, fun _ h => h⟩,
      fun ad w hm => (by cases hm), fun _ _ _ h => h.mono le, fun b k w _ hw _ => ?_⟩, fun _ _ _ _ _ => rfl,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => read_m1 _⟩, (fun h => by cases h), rfl, rfl⟩
    exfalso
    have hb : b ∈ T.val := by
      have hm := BeamcProofs.CertCheck.Region.contains_mem hw.1
      simpa [BeamcProofs.CertCheck.ApplyGcSpec.gcState, BeamcProofs.Ssa.deref_val] using hm
    replace hb := (hT b hb).1
    rw [terms1] at hb
    cases hb

/-- **The walk goes on across the moving collection**: the checker accepts it (`gc_run`), the walk's
state is coherent before it at entry words `c0` and after it at `c1`, and `rbx`'s entry word
moved. -/
theorem caller_root_moves : ∃ Zn,
    CohAtP (Frame c0 0x1000#64 0x10000#64) Zn (rd m0) view (fun _ _ => none) ma (fun _ => none)
      (fun _ => none) lits (ar, st 0#u32) ∧
    CohAtP (Frame c1 0x1000#64 0x10000#64) Zn (rd m1) view (fun _ _ => none) ma (fun _ => none)
      (fun _ => none) lits (ar, stAfter) ∧
    c0 3 ≠ c1 3 := by
  obtain ⟨Zn, hz⟩ := BeamcProofs.CertCheck.BootMax.max_regionFacts (E := E) (ρ := ρ) (st := st 0#u32)
    rfl rfl rfl rfl rfl (by decide)
  refine ⟨Zn, before hz, ?_, by decide⟩
  refine cohAtP_applyGc_pin (wordStable_frame _ _ _).frame (wordStable_frame _ _ _).frame (rd m0) (rd m1) gc_run
    (before hz) facts ?_ (inArena 1#u32 _) (prem Zn) (by simp [st, alloc.vec.Vec.new])
  intro i w _ h
  exact noVal h

/-- **With the entry words kept, there is no such state**: after the collection the save slot holds
`new`, and a frame that still says `rbx`'s entry word is `old` contradicts it. -/
theorem old_frame_fails {Zn : BeamcProofs.CertCheck.Region.Zones} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {vn} {pin : Nat → Option (BitVec 64)} :
    ¬ CohAtP (Frame c0 0x1000#64 0x10000#64) Zn (rd m1) hv cm ma vn pin lits (ar, stAfter) := by
  rintro ⟨-, -, -, -, E, ρ, φ, hc, -, -, -, -, -, -, -, ema, -, -, hf⟩
  have h := hc.hm.facts.2 m1 (by rw [ema]; rfl) 0 (by simp [stAfter, st, vec]) (by simp [stAfter, st])
  have h3 := hc.pv.csr 3 3#u8 rfl
  rw [hf.1] at h3
  have h3' : c0 3 = ρ 3 := Option.some.inj h3
  have h' : new = ρ 3 := (read_m1 _).symm.trans h
  rw [← h3'] at h'
  exact absurd h' (by decide)

end BeamcProofs.CertCheck.CsrMoveWitness

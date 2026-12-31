import BeamcProofs.RouteB.Checker.SideOf

/-!
# What the walk knows of the values its collections moved (MOVED-OK; G7)

`MState.moved` names, for each epoch a collection opened, the words of root registers there. That a name represents what
its old word represented is a fact between two epochs, so the walk keeps it as `PastVal`: each closed epoch has a
valuation of the final arena (`EpochAt`), at which the entries between closed epochs rename right; the entries of the
current epoch, whose valuation is still open, rename right at the word each name is pinned to.

* `trim hv m`: the machine's view `hv` where it reads the memory `m` its epoch opened with. A closed epoch's valuation
  takes it as its view: it is the largest view the epoch's loads agree with, so no valuation has to be named.
* `EpochAt`: what a look (`MovedWords`) uses of one epoch; `PastVal`: of every closed one, and the names so far.
* `PastVal.close`: the current epoch closes; `PastVal.keep`: a step inside it.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.MovedWords

open BeamcCore.CertCheck
open BeamcProofs.Sim (HeapView FullRepr LaneRepr Memory)
open BeamcProofs.SsaSym (Env denote valLane)
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal applyWrites)
open BeamcProofs.RouteB.Cut.Word (ValSem NoGc)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena
abbrev P := certcheck_mach.path_check.P

/-! ## One epoch -/

/-- Every pair `(n, k)` of the seed: word node `k` represents the value node `n` in the epoch's view. -/
def SeedOK (V : Env) (Ew : WEnv) (ρ : Nat → BitVec 64) (a : Arena) (seed : List (U32 × U32)) : Prop :=
  ∀ p ∈ seed, ∀ v, denote (absArena a) V p.1.val = some v → LaneRepr Ew.view (valLane v) (ρ p.2.val) v

theorem seedOK_nil {V : Env} {Ew : WEnv} {ρ : Nat → BitVec 64} {a : Arena} : SeedOK V Ew ρ a [] :=
  fun _ h => absurd h List.not_mem_nil

/-- The epoch's allocations, if it has any: its writes `mem` over its memory `M`, from `heap0` up to `heap`, are what
the machine's view `hv` reads there. -/
def RegionOK (ar : Arena) (ρ : Nat → BitVec 64) (hv : HeapView) (M : BeamcProofs.Sim.Memory) (mem : List (U32 × U8 × U32))
    (heap heap0 : U32) (room stack_lo stack_hi : I64) : Prop :=
  heap ≠ ssa_sym.sym.NONE → heap0 ≠ ssa_sym.sym.NONE → 0 < room.val →
    (∀ x ∈ mem, x.2.1 = 8#u8) ∧ room.val < 2 ^ 63 - 1 ∧ (ρ heap0.val).toNat ≤ (ρ heap.val).toNat ∧
      (ρ heap0.val).toNat % 8 = 0 ∧ (∀ x, (ρ heap0.val).toNat ≤ x → x + 8 ≤ (ρ heap.val).toNat →
        hv.stable x = BeamcProofs.Sim.Memory.words (applyWrites ρ M mem) x) ∧
      (∀ (arX : Arena) (x : U32 × U8 × U32) (b : U32),
        x ∈ mem → arX.nodes.val <+: ar.nodes.val →
        (∃ off0, certcheck_mach.base_off arX x.1 = ok (b, off0)) →
        (arX.nodes.val[b.val]? = some .SpEntry ∨ arX.nodes.val[b.val]? = some .Ctx) →
        ∀ a, (ρ heap0.val).toNat ≤ a → a + 8 ≤ (ρ heap.val).toNat →
          BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ x.1.val) x.2.1.val (BitVec.ofNat 64 a) 8) ∧
      (∀ x w,
        (certcheck_mach.path_check.alloc_apart_ctx ar x w = ok true ∨
          certcheck_mach.path_check.alloc_apart_stack ar x w stack_lo stack_hi = ok true) →
        ∀ (rel : I64), room > 0#i64 → rel >= 0#i64 →
          core.num.I64.saturating_add rel 8#i64 <= room →
          BeamcProofs.CertCheck.MemReadSem.ByteApart (ρ x.val) w.val (ρ heap0.val + rel.bv) 8)

/-- Whether epoch `i` was opened by a recorded barrier that does not collect (`!barrier_collects`). -/
def isNcBar (ps : P) (i : Nat) : Prop :=
  0 < i ∧ ∃ b ∈ ps.bars.val, b.epoch.val = i - 1 ∧ certcheck_mach.barrier_collects b.op = ok false

/-- No collecting boundary lies in `(y, e]`: every epoch there is either absent from `gc_epochs` or opened by a
non-collecting barrier (`!barrier_collects`). -/
def NoMove (ps : P) (y e : Nat) : Prop :=
  y ≤ e ∧ ∀ j : U32, y < j.val → j.val ≤ e → j ∉ ps.gc_epochs.val ∨ isNcBar ps j.val

theorem NoMove.of_noGc {ps : P} {y e : Nat} (h : NoGc ps.gc_epochs.val y e) : NoMove ps y e :=
  ⟨h.1, fun j h1 h2 => .inl fun hm => by rcases h.2 j hm with l | r <;> omega⟩

/-- **What the search uses of epoch `e`** of the record `ps`, at the final arena `a`: a valuation `(Ew, ρ)` of it, the
view `hv` where the epoch ended and the memory `M` it began with. -/
structure EpochAt (f : BeamcCore.Opt.ssa.SsaFunction) (V : Env) (a : Arena) (ps : P) (e : U32) (Ew : WEnv)
    (ρ : Nat → BitVec 64) (hv : HeapView) (M : BeamcProofs.Sim.Memory) : Prop where
  pv : PathVal (wArena a) Ew ρ
  vsem : ValSem f V a Ew
  vle : Ew.view.Le hv
  memAt_y : Ew.memAt e.val = some M
  wfrom : ∀ lits alv, certcheck_mach.path_check.lits_at ps e = ok lits →
    certcheck_mach.path_check.alive_at ps e = ok alv → ∀ seed : Slice (U32 × U32), SeedOK V Ew ρ a seed.val →
    ∀ (ar arW : Arena) (u w : U32) (work work1 : U64), certcheck_word.wexpand_from ar lits
      (alloc.vec.Vec.deref alv) seed u e work = ok (w, arW, work1) → w ≠ ssa_sym.sym.NONE →
    arW.nodes.val <+: a.nodes.val → arW.overflow = false →
    ∀ x, denote (absArena a) V u.val = some x → LaneRepr Ew.view (valLane x) (ρ w.val) x
  /-- An epoch since the last collection gives the value words too, over its own loads (BIFCMP-EPOCH-CARRY). -/
  carry : ∀ lits alv, certcheck_mach.path_check.lits_at ps e = ok lits →
    certcheck_mach.path_check.alive_at ps e = ok alv → ∀ y : U32, NoGc ps.gc_epochs.val y.val e.val →
    ∀ (ar arW : Arena) (u w : U32) (work work1 : U64), certcheck_word.wexpand ar lits
      (alloc.vec.Vec.deref alv) u y work = ok (w, arW, work1) → w ≠ ssa_sym.sym.NONE →
    arW.nodes.val <+: a.nodes.val → arW.overflow = false →
    ∀ x, denote (absArena a) V u.val = some x → LaneRepr hv (valLane x) (ρ w.val) x
  now : e = ps.epoch → RegionOK a ρ hv M ps.mem.val ps.heap ps.heap0 ps.room ps.stack_lo ps.stack_hi
  past : e ≠ ps.epoch → ∀ p ∈ ps.past.val, p.epoch = e → RegionOK a ρ hv M p.mem.val p.heap p.heap0 p.room ps.stack_lo ps.stack_hi

/-! ## The machine's view where it reads the epoch's memory -/

/-- **`hv` where it reads `m`**: the words of `hv` that `m` holds. -/
def trim (hv : HeapView) (m : Memory) : HeapView :=
  { hv with stable := fun a => if hv.stable a = Memory.words m a then hv.stable a else none }

theorem trim_le {hv : HeapView} {m : Memory} : (trim hv m).Le hv := by
  refine ⟨fun a x h => ?_, fun _ bs h => ⟨bs, h, List.prefix_refl _⟩, rfl⟩
  simp only [trim] at h
  split at h
  · exact h
  · cases h

theorem trim_mem {hv : HeapView} {m : Memory} {a : Nat} {x : UInt64} (h : (trim hv m).stable a = some x) :
    Memory.words m a = some x := by
  simp only [trim] at h
  split at h
  · rename_i e; rw [← e]; exact h
  · cases h

/-- Every view below `hv` that `m` holds is below `trim hv m`. -/
theorem le_trim {v hv : HeapView} {m : Memory} (le : v.Le hv)
    (hm : ∀ a x, v.stable a = some x → Memory.words m a = some x) : v.Le (trim hv m) := by
  refine ⟨fun a x h => ?_, le.2.1, le.2.2⟩
  have e : hv.stable a = Memory.words m a := by rw [le.1 a x h, hm a x h]
  simp only [trim]
  rw [if_pos e]
  exact le.1 a x h

theorem trim_mono {hv hv' : HeapView} {m : Memory} (le : hv.Le hv') : (trim hv m).Le (trim hv' m) :=
  le_trim ⟨fun a x h => le.1 a x (trim_le.1 a x h), le.2.1, le.2.2⟩ fun _ _ h => trim_mem h

/-! ## The closed epochs -/

/-- **What the walk knows of its closed epochs**, those before `cur`, at the final arena `a` of the record `q`: each has
a valuation (`EpochAt`), and an entry `(e, w, k)` of `mv` renames right: what `w` represented where epoch `e - 1` ended,
`k` represents where `e` opened, and stays valid at every later epoch with no collection in between (`NoGc`). For the
open epoch `cur` this is said at the word `k` is pinned to, in its view `v`. -/
def PastVal (f : BeamcCore.Opt.ssa.SsaFunction) (V : Env) (a : Arena) (q : P) (mv : List (U32 × U32 × U32)) (cur : U32)
    (npin : Nat → Option (BitVec 64)) (v hvCur : HeapView) (ma : Nat → Option Memory)
    (lit0 : Nat → Option (BitVec 64)) : Prop :=
  ∃ (Ev : Nat → WEnv) (rv : Nat → Nat → BitVec 64) (hv : Nat → HeapView) (Mv : Nat → Memory),
    (∀ e : U32, e.val < cur.val → EpochAt f V a q e (Ev e.val) (rv e.val) (hv e.val) (Mv e.val) ∧
      (Ev e.val).memAt = ma ∧ (Ev e.val).literal = lit0) ∧
    (∀ y e : U32, y.val ≤ e.val → e.val < cur.val → NoMove q y.val e.val →
      (Ev y.val).view.Le (hv e.val) ∧ (hv y.val).Le (hv e.val) ∧
      ∀ qy alv, certcheck_mach.path_check.epoch_view q y (Array.to_slice (Std.Array.empty (U32 × U32))) = ok qy →
        certcheck_mach.path_check.alive_at qy y = ok alv →
        (∀ z ∈ alv.val, rv e.val z.val = rv y.val z.val) ∧
        (qy.room > 0#i64 → qy.heap0 ≠ ssa_sym.sym.NONE → rv e.val qy.heap0.val = rv y.val qy.heap0.val)) ∧
    (∀ y : U32, y.val < cur.val → NoMove q y.val cur.val → (Ev y.val).view.Le v ∧ (hv y.val).Le hvCur) ∧
    (∀ y : U32, y.val < cur.val → NoMove q y.val cur.val →
      ∀ qy alv, certcheck_mach.path_check.epoch_view q y (Array.to_slice (Std.Array.empty (U32 × U32))) = ok qy →
        certcheck_mach.path_check.alive_at qy y = ok alv →
        (∀ z ∈ alv.val, npin z.val = some (rv y.val z.val)) ∧
        (qy.room > 0#i64 → qy.heap0 ≠ ssa_sym.sym.NONE → npin qy.heap0.val = some (rv y.val qy.heap0.val))) ∧
    ∀ m ∈ mv, 0 < m.1.val →
      (m.1.val < cur.val → ∀ x, FullRepr (hv (m.1.val - 1)) (rv (m.1.val - 1) m.2.1.val) x →
        FullRepr (Ev m.1.val).view (rv m.1.val m.2.2.val) x) ∧
      (∀ e : Nat, m.1.val ≤ e → e < cur.val → NoGc q.gc_epochs.val m.1.val e →
        ∀ x, FullRepr (hv (m.1.val - 1)) (rv (m.1.val - 1) m.2.1.val) x →
          FullRepr (Ev e).view (rv e m.2.2.val) x) ∧
      (m.1.val ≤ cur.val → NoGc q.gc_epochs.val m.1.val cur.val → ∃ b, npin m.2.2.val = some b ∧
        ∀ x, FullRepr (hv (m.1.val - 1)) (rv (m.1.val - 1) m.2.1.val) x → FullRepr v b x)

section Past
variable {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} {a : Arena} {q : P} {mv : List (U32 × U32 × U32)} {cur : U32}
  {npin npin' : Nat → Option (BitVec 64)} {v v' hvCur hvCur' : HeapView}
  {ma : Nat → Option Memory} {lit0 : Nat → Option (BitVec 64)}

/-- At the walk's start: no epoch is closed, nothing is named. -/
theorem pastVal_nil (E0 : WEnv) (h : cur.val = 0) : PastVal f V a q [] cur npin v hvCur ma lit0 := by
  refine ⟨fun _ => E0, fun _ _ => 0, fun _ => v, fun _ => fun _ => 0, fun e he => ?_,
    fun _ _ _ he _ => by omega, fun _ hy _ => by omega, fun _ hy _ => by omega, fun _ hm => ?_⟩
  · omega
  · cases hm

/-- **A step inside the epoch**: the pins stay and the view grows. -/
theorem PastVal.keep (h : PastVal f V a q mv cur npin v hvCur ma lit0) (hp : ∀ x, npin' x = npin x)
    (le : v.Le v') (hleC : hvCur.Le hvCur') :
    PastVal f V a q mv cur npin' v' hvCur' ma lit0 := by
  obtain ⟨Ev, rv, hv, Mv, hE, hle, hcur, hpin, hm⟩ := h
  refine ⟨Ev, rv, hv, Mv, hE, hle,
    fun y hy hnm => ⟨(hcur y hy hnm).1.trans le, (hcur y hy hnm).2.trans hleC⟩,
    fun y hy hnm qy alv hqy hay =>
      ⟨fun z hz => (hp _).trans ((hpin y hy hnm qy alv hqy hay).1 z hz),
       fun hpos hne => (hp _).trans ((hpin y hy hnm qy alv hqy hay).2 hpos hne)⟩,
    fun m hmem h0 => ⟨(hm m hmem h0).1, (hm m hmem h0).2.1, fun leM ng => ?_⟩⟩
  obtain ⟨b, hb, r⟩ := (hm m hmem h0).2.2 leM ng
  exact ⟨b, (hp _).trans hb, fun x hx => FullRepr.mono le (r x hx)⟩

/-- More nodes pinned. -/
theorem PastVal.pins (h : PastVal f V a q mv cur npin v hvCur ma lit0)
    (more : ∀ x w, npin x = some w → npin' x = some w) :
    PastVal f V a q mv cur npin' v hvCur ma lit0 := by
  obtain ⟨Ev, rv, hv, Mv, hE, hle, hcur, hpin, hm⟩ := h
  refine ⟨Ev, rv, hv, Mv, hE, hle, hcur,
    fun y hy hnm qy alv hqy hay =>
      ⟨fun z hz => more _ _ ((hpin y hy hnm qy alv hqy hay).1 z hz),
       fun hpos hne => more _ _ ((hpin y hy hnm qy alv hqy hay).2 hpos hne)⟩,
    fun m hmem h0 => ⟨(hm m hmem h0).1, (hm m hmem h0).2.1, fun leM ng => ?_⟩⟩
  obtain ⟨b, hb, r⟩ := (hm m hmem h0).2.2 leM ng
  exact ⟨b, more _ _ hb, r⟩

/-- **The epoch closes** at a valuation `(E, ρ)` that has the pinned words, in a view above the one the names were
right in, and the next one opens with the names `nw`. -/
theorem PastVal.close (h : PastVal f V a q mv cur npin v hvCur ma lit0) {cur' : U32} (hc : cur'.val = cur.val + 1)
    {E : WEnv} {ρ : Nat → BitVec 64} {hvc : HeapView} {M : Memory} (hE : EpochAt f V a q cur E ρ hvc M)
    (hEma : E.memAt = ma) (hElit : E.literal = lit0) (hvC : hvc = hvCur)
    (le : v.Le E.view)
    (pins : ∀ x w, npin x = some w → ρ x = w) (up : ∀ m ∈ mv, m.1.val ≤ cur.val) {nw : List (U32 × U32 × U32)}
    (new : ∀ m ∈ nw, m.1.val = cur'.val ∧ ∃ b, npin' m.2.2.val = some b ∧
      ∀ x, FullRepr hvc (ρ m.2.1.val) x → FullRepr v' b x)
    (carry : (cur' ∈ q.gc_epochs.val ∧ ¬ isNcBar q cur'.val) ∨
      ((∀ x w, npin x = some w → npin' x = some w) ∧ hvCur.Le hvCur' ∧ v.Le v' ∧ E.view.Le v' ∧
        ∀ qy alv, certcheck_mach.path_check.epoch_view q cur (Array.to_slice (Std.Array.empty (U32 × U32))) = ok qy →
          certcheck_mach.path_check.alive_at qy cur = ok alv →
          (∀ z ∈ alv.val, npin' z.val = some (ρ z.val)) ∧
          (qy.room > 0#i64 → qy.heap0 ≠ ssa_sym.sym.NONE → npin' qy.heap0.val = some (ρ qy.heap0.val)))) :
    PastVal f V a q (mv ++ nw) cur' npin' v' hvCur' ma lit0 := by
  obtain ⟨Ev, rv, hv, Mv, hP, hle, hcur, hpin, hm⟩ := h
  refine ⟨fun n => if n = cur.val then E else Ev n, fun n => if n = cur.val then ρ else rv n,
    fun n => if n = cur.val then hvc else hv n, fun n => if n = cur.val then M else Mv n, fun e he => ?_,
    fun y e hye he hnm => ?_, fun y hy hnm => ?_, fun y hy hnm qy alv hqy hay => ?_, fun m hmem h0 => ?_⟩
  · by_cases hx : e.val = cur.val
    · obtain rfl : e = cur := UScalar.eq_of_val_eq hx
      simp only [if_true]
      exact ⟨hE, hEma, hElit⟩
    · simp only [if_neg hx]
      exact hP e (by omega)
  · by_cases hec : e.val = cur.val
    · simp only [if_pos hec]
      by_cases hyc : y.val = cur.val
      · simp only [if_pos hyc]
        exact ⟨hE.vle, BeamcProofs.Sim.HeapView.Le.refl _, fun _ _ _ _ => ⟨fun _ _ => by simp, fun _ _ => by simp⟩⟩
      · simp only [if_neg hyc]
        have hnm0 : NoMove q y.val cur.val := ⟨by omega, fun j hj1 hj2 => hnm.2 j hj1 (by omega)⟩
        exact ⟨((hcur y (by omega) hnm0).1.trans le).trans hE.vle, hvC ▸ (hcur y (by omega) hnm0).2,
          fun qy alv hqy hay =>
            ⟨fun z hz => pins _ _ ((hpin y (by omega) hnm0 qy alv hqy hay).1 z hz),
             fun hpos hne => pins _ _ ((hpin y (by omega) hnm0 qy alv hqy hay).2 hpos hne)⟩⟩
    · have hyne : ¬ y.val = cur.val := by omega
      simp only [if_neg hec, if_neg hyne]
      exact hle y e hye (by omega) hnm
  · rcases carry with ⟨hgc, hnnc⟩ | ⟨_, hvcLe, vle, hEv, _⟩
    · rcases hnm.2 cur' (by omega) (by omega) with hnot | hnc
      · exact absurd hgc hnot
      · exact absurd hnc hnnc
    · by_cases hyc : y.val = cur.val
      · simp only [if_pos hyc]
        exact ⟨hEv, hvC ▸ hvcLe⟩
      · simp only [if_neg hyc]
        have hnm0 : NoMove q y.val cur.val := ⟨by omega, fun j hj1 hj2 => hnm.2 j hj1 (by omega)⟩
        exact ⟨(hcur y (by omega) hnm0).1.trans vle, (hcur y (by omega) hnm0).2.trans hvcLe⟩
  · rcases carry with ⟨hgc, hnnc⟩ | ⟨mpin, _, _, _, curPin⟩
    · rcases hnm.2 cur' (by omega) (by omega) with hnot | hnc
      · exact absurd hgc hnot
      · exact absurd hnc hnnc
    · by_cases hyc : y.val = cur.val
      · simp only [if_pos hyc]
        have hy_eq : y = cur := UScalar.eq_of_val_eq hyc
        subst hy_eq
        exact curPin qy alv hqy hay
      · simp only [if_neg hyc]
        have hnm0 : NoMove q y.val cur.val := ⟨by omega, fun j hj1 hj2 => hnm.2 j hj1 (by omega)⟩
        exact ⟨fun z hz => mpin _ _ ((hpin y (by omega) hnm0 qy alv hqy hay).1 z hz),
               fun hpos hne => mpin _ _ ((hpin y (by omega) hnm0 qy alv hqy hay).2 hpos hne)⟩
  · rcases List.mem_append.mp hmem with hm0 | hm0
    · have u := up m hm0
      have n1 : ¬ m.1.val - 1 = cur.val := by omega
      have hopen : ∀ (ng : NoGc q.gc_epochs.val m.1.val cur.val),
          ∃ b, npin m.2.2.val = some b ∧ ∀ x, FullRepr (hv (m.1.val - 1)) (rv (m.1.val - 1) m.2.1.val) x →
            FullRepr v b x := fun ng => (hm m hm0 h0).2.2 u ng
      refine ⟨fun _ x hx => ?_, fun e hme he ng x hx => ?_, fun _ ng => ?_⟩
      · simp only [if_neg n1] at hx
        by_cases hc1 : m.1.val = cur.val
        · obtain ⟨b, hb, r⟩ := hopen ⟨by omega, fun _ _ => by omega⟩
          simp only [if_pos hc1]
          rw [pins _ _ hb]
          exact FullRepr.mono le (r x hx)
        · simp only [if_neg hc1]
          exact (hm m hm0 h0).1 (by omega) x hx
      · simp only [if_neg n1] at hx
        by_cases hec : e = cur.val
        · subst hec
          obtain ⟨b, hb, r⟩ := hopen ng
          simp only [if_true]
          rw [pins _ _ hb]
          exact FullRepr.mono le (r x hx)
        · simp only [if_neg hec]
          exact (hm m hm0 h0).2.1 e hme (by omega) ng x hx
      · rcases carry with ⟨hgc, _⟩ | ⟨mpin, _, vle, _, _⟩
        · rcases ng.2 cur' hgc with hle | hlt <;> omega
        · have ng0 : NoGc q.gc_epochs.val m.1.val cur.val := ⟨u, fun g hg => by
            rcases ng.2 g hg with l | r
            · exact .inl l
            · exact .inr (by omega)⟩
          obtain ⟨b, hb, r⟩ := hopen ng0
          refine ⟨b, mpin _ _ hb, fun x hx => ?_⟩
          simp only [if_neg n1] at hx
          exact FullRepr.mono vle (r x hx)
    · obtain ⟨e1, b, hb, r⟩ := new m hm0
      refine ⟨fun lt => by omega, fun e hme he => by omega, fun _ _ => ⟨b, hb, fun x hx => r x ?_⟩⟩
      have n1 : cur'.val - 1 = cur.val := by omega
      simp only [e1, n1, if_true] at hx
      exact hx

end Past

end BeamcProofs.CertCheck.MovedWords

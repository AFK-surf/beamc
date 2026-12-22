import BeamcProofs.CertCheck.Witness
import BeamcProofs.CertCheck.CutInv0
import BeamcProofs.CertCheck.ArenaFactsOk
import BeamcProofs.SsaSym.SrcLanes

/-!
# R10 witness for `inv0`, certificate half (`max(a, b)`, hand-written)

On the certificate of `Witness.lean` (`max(a, b)` on `I64`, one segment, two paths), for every
`CutCtx` carrying it (`IsMax`: P3's `BootMax.Xmax`, which adds the lowered code and the boot
contract `boot_max`):

* both paths are accepted by `path` from the arena `run` interns, evaluated by `cbv`;
* at walk index 0 each accepted path has a target walk state (`TgtAt … 0`) and an arm trace (`PathTrace`) of
  positive length, so `Inv … 0`'s antecedents are met (it is not vacuously true);
* `srcStartBlock` holds (both paths' src walks start at block 0, the block of cut 0);
* `finish_barrier`'s growth is proved (`barGrows`).

The certificate is a hand-written fixture (lead R10 12-15 23:31): the real-object half is the OPEN
row `CUTWALK-INV0-REAL-WITNESS` in `proofs/scoreboard/PER_PROCESS_GAPS.jsonl`.
-/

namespace BeamcProofs.CertCheck.Inv0Witness

open Aeneas Aeneas.Std Result BeamcCore.CertCheck beamc_core
open scoped BeamcProofs.CertCheck.Eval
open BeamcProofs.CertCheck.Witness
open BeamcProofs.CertCheck.CutWalk

set_option maxRecDepth 131072
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 20000000

/-- `run`'s interning: the nodes `r0, r1, cmp, cond` and the arena. -/
def pre : Result (Std.U32 × Std.U32 × Std.U32 × Std.U32 × BeamcCore.Opt.ssa_sym.sym.Arena) := do
  let (r0, ar) ← ssa_sym.sym.Arena.intern ar0 inReg0
  let (r1, ar) ← ssa_sym.sym.Arena.intern ar inReg1
  let (cmp, ar) ← ssa_sym.sym.Arena.intern ar (.Sub r0 r1)
  let (fl, ar) ← ssa_sym.sym.Arena.intern ar inFlags
  let (cond, ar) ← ssa_sym.sym.Arena.intern ar (.SetCC 2#u8 fl fl)
  ok (r0, r1, cmp, cond, ar)

/-- `run`'s segment. -/
def segsMax : Slice opt_verify.seg.Segment :=
  Slice.from [maxSeg 0#u32 1#u32 2#u32 4#u32] (by scalar_tac)

/-- No BIF keys. -/
def bifsMax : Slice (Std.U32 × Std.U32 × Std.Usize) := Slice.from [] (by scalar_tac)

/-- A `CutCtx` carrying `max`'s certificate. -/
structure IsMax {World : Type} (X : CutCtx World) : Prop where
  f : X.f = maxFn
  cert : X.cert = maxCert
  abi : X.abi = Witness.abi
  segs : X.segs = segsMax
  bifs : X.bifs = bifsMax

/-- `LaneFits` as a test. -/
def fitsB : Option BeamcCore.Opt.ssa.ValType → Option BeamcCore.Opt.ssa.ValType → Bool
  | none, _ => true
  | some t, some s => BeamcProofs.SsaSym.valTypeCode s == BeamcProofs.SsaSym.valTypeCode t
  | some _, none => false

/-- The operands `a`, `b` have the lanes of operation code `o`, as a test. -/
def opB (f : BeamcCore.Opt.ssa.SsaFunction) (A : BeamcProofs.SsaSym.Arena) (o a b : Nat) : Bool :=
  match BeamcProofs.SsaSym.opSig o with
  | some ([x], _) => fitsB x (BeamcProofs.SsaSym.laneOf f A a) && b == BeamcProofs.SsaSym.NONE
  | some ([x, y], _) => fitsB x (BeamcProofs.SsaSym.laneOf f A a) &&
      (b == BeamcProofs.SsaSym.NONE || fitsB y (BeamcProofs.SsaSym.laneOf f A b))
  | _ => false

/-- One node of `TypedOps`, as a test. -/
def nodeB (f : BeamcCore.Opt.ssa.SsaFunction) (A : BeamcProofs.SsaSym.Arena) : BeamcProofs.SsaSym.Node → Bool
  | .op o a b => opB f A o a b
  | .fails o a b => opB f A o a b
  | _ => true

/-- `TypedOps` as a test. -/
def typedB (f : BeamcCore.Opt.ssa.SsaFunction) (A : BeamcProofs.SsaSym.Arena) : Bool := A.all (nodeB f A)

theorem fitsB_sound {x a : Option BeamcCore.Opt.ssa.ValType} (h : fitsB x a = true) :
    BeamcProofs.SsaSym.LaneFits x a := by
  cases x with
  | none => trivial
  | some t =>
    cases a with
    | none => cases h
    | some s =>
      have e : BeamcProofs.SsaSym.valTypeCode s = BeamcProofs.SsaSym.valTypeCode t := by
        simpa [fitsB] using h
      simp [BeamcProofs.SsaSym.LaneFits, e]

theorem opB_sound {f : BeamcCore.Opt.ssa.SsaFunction} {A : BeamcProofs.SsaSym.Arena} {o a b : Nat}
    (h : opB f A o a b = true) : BeamcProofs.SsaSym.Ext.OpFits o (BeamcProofs.SsaSym.laneOf f A a)
      (BeamcProofs.SsaSym.laneOf f A b) (b = BeamcProofs.SsaSym.NONE) := by
  unfold opB at h
  split at h
  · rename_i x out hs
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨[x], out, hs, fitsB_sound h.1, h.2⟩
  · rename_i x y out hs
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact ⟨[x, y], out, hs, fitsB_sound h.1, h.2.imp id fitsB_sound⟩
  · cases h

theorem typedB_sound {f : BeamcCore.Opt.ssa.SsaFunction} {A : BeamcProofs.SsaSym.Arena}
    (h : typedB f A = true) : BeamcProofs.SsaSym.TypedOps f A := by
  rw [BeamcProofs.SsaSym.Ext.typedOps_iff]
  intro j o a b hj
  have all := List.all_eq_true.mp h
  rcases hj with hj | hj
  · exact opB_sound (all _ (List.mem_of_getElem? hj))
  · exact opB_sound (all _ (List.mem_of_getElem? hj))

/-- No value of `l` is in `seen` or has two leaves, as a test. -/
def valsB : List BeamcCore.Opt.ssa_sym.sym.Node → List Nat → Bool
  | [], _ => true
  | .Val k :: t, seen => !seen.contains k.val && valsB t (k.val :: seen)
  | _ :: t, seen => valsB t seen

theorem valsB_sound : ∀ (l : List BeamcCore.Opt.ssa_sym.sym.Node) (seen : List Nat), valsB l seen = true →
    (∀ (i : Nat) (k : Std.U32), l[i]? = some (.Val k) → k.val ∉ seen) ∧
    ∀ (i j : Nat) (k : Std.U32), l[i]? = some (.Val k) → l[j]? = some (.Val k) → i = j := by
  intro l
  induction l with
  | nil => exact fun seen _ => ⟨fun i k h => by simp at h, fun i j k h => by simp at h⟩
  | cons n t ih =>
    intro seen h
    by_cases hn : ∃ k, n = .Val k
    · obtain ⟨k0, rfl⟩ := hn
      simp only [valsB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      obtain ⟨h0, h1⟩ := h
      obtain ⟨a, b⟩ := ih _ h1
      refine ⟨fun i k hi => ?_, fun i j k hi hj => ?_⟩
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq,
            BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at hi
          subst hi; exact h0
        | succ i => exact fun hm => a i k (by simpa using hi) (List.mem_cons_of_mem _ hm)
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq,
            BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at hi
          subst hi
          cases j with
          | zero => rfl
          | succ j => exact (a j _ (by simpa using hj) (List.mem_cons_self ..)).elim
        | succ i =>
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq,
              BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at hj
            subst hj
            exact (a i _ (by simpa using hi) (List.mem_cons_self ..)).elim
          | succ j => rw [b i j k (by simpa using hi) (by simpa using hj)]
    · have ht : valsB t seen = true := by
        cases n <;> first | exact h | exact (hn ⟨_, rfl⟩).elim
      obtain ⟨a, b⟩ := ih _ ht
      have h0 : ∀ k, (n :: t)[0]? ≠ some (BeamcCore.Opt.ssa_sym.sym.Node.Val k) := by
        intro k e
        exact hn ⟨k, by simpa using e⟩
      refine ⟨fun i k hi => ?_, fun i j k hi hj => ?_⟩
      · cases i with
        | zero => exact (h0 k hi).elim
        | succ i => exact a i k (by simpa using hi)
      · cases i with
        | zero => exact (h0 k hi).elim
        | succ i =>
          cases j with
          | zero => exact (h0 k hj).elim
          | succ j => rw [b i j k (by simpa using hi) (by simpa using hj)]

/-- No literal address among the nodes, as a test. -/
def noLitB : List BeamcCore.Opt.ssa_sym.sym.Node → Bool
  | [] => true
  | .Literal _ :: _ => false
  | _ :: t => noLitB t

theorem noLitB_sound : ∀ l, noLitB l = true → ∀ (i : Nat) (n : Std.U32),
    l[i]? ≠ some (BeamcCore.Opt.ssa_sym.sym.Node.Literal n)
  | [], _, _, _, e => by simp at e
  | x :: t, h, 0, n, e => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e
    subst e
    exact Bool.false_ne_true h
  | x :: t, h, i + 1, n, e => by
    have ht : noLitB t = true := by
      cases x <;> first | exact h | exact (Bool.false_ne_true h).elim
    exact noLitB_sound t ht i n (by simpa using e)

/-- Path `pi` of cut 0 from `run`'s arena: its verdict, and of the arena it ends in `arena_facts_ok`, no
overflow, `TypedOps`, `ValUniq` and no literal address. -/
def accR (pi : Std.Usize) : Result (Std.U8 × Bool × Bool × Bool × Bool × Bool) := do
  let (_, _, _, _, ar) ← pre
  let (c, a, _) ← certcheck_mach.path_check.path ar maxFn segsMax maxCert pi 0#usize bifsMax
    Witness.abi 0#u64
  let b ← certcheck_mach.arena_facts_ok a
  ok (c, b, a.overflow, typedB maxFn (BeamcProofs.SsaSym.Ext.absArena a), valsB a.nodes.val [], noLitB a.nodes.val)

-- One declaration per host width, so that each evaluation has its own heartbeat budget.
theorem accR032 (h : System.Platform.numBits = 32) : accR 0#usize = ok (0#u8, true, false, true, true, true) := by
  unfold accR pre
  conv_lhs => cbv
  rfl

theorem accR064 (h : System.Platform.numBits = 64) : accR 0#usize = ok (0#u8, true, false, true, true, true) := by
  unfold accR pre
  conv_lhs => cbv
  rfl

theorem accR132 (h : System.Platform.numBits = 32) : accR 1#usize = ok (0#u8, true, false, true, true, true) := by
  unfold accR pre
  conv_lhs => cbv
  rfl

theorem accR164 (h : System.Platform.numBits = 64) : accR 1#usize = ok (0#u8, true, false, true, true, true) := by
  unfold accR pre
  conv_lhs => cbv
  rfl

theorem accR0 : accR 0#usize = ok (0#u8, true, false, true, true, true) :=
  System.Platform.numBits_eq.elim accR032 accR064

theorem accR1 : accR 1#usize = ok (0#u8, true, false, true, true, true) :=
  System.Platform.numBits_eq.elim accR132 accR164

theorem valid_eq : opt_verify.VALID = 0#u8 := by simp [opt_verify.VALID]

theorem path_of_accR (S : Nat → Prop) {pi : Std.Usize}
    (h : accR pi = ok (0#u8, true, false, true, true, true)) :
    ∃ ar a w, certcheck_mach.path_check.path ar maxFn segsMax maxCert pi 0#usize bifsMax
      Witness.abi 0#u64 = ok (opt_verify.VALID, a, w) ∧ EndFacts maxFn S a := by
  unfold accR at h
  obtain ⟨⟨_, _, _, _, ar⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨c, a, w⟩, hp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, no, ty, vu, nl⟩ := e
  obtain ⟨fa, len⟩ := BeamcProofs.CertCheck.ArenaFactsOk.facts_of_ok hb no
  exact ⟨ar, a, w, by rw [hp, valid_eq], fa, by omega, typedB_sound ty, (valsB_sound _ _ vu).2,
    fun i n hi => (noLitB_sound _ nl i n hi).elim⟩

variable {World : Type}

/-- **Both paths of cut 0 are accepted.** -/
theorem accepted {X : CutCtx World} (hX : IsMax X) {pi : Std.Usize}
    (hpi : pi = 0#usize ∨ pi = 1#usize) : ∃ ar0, Accepted X pi 0#usize ar0 0#u64 := by
  obtain ⟨hf, hc, ha, hs, hb⟩ := hX
  unfold Accepted
  rw [hf, hc, ha, hs, hb]
  rcases hpi with rfl | rfl
  · obtain ⟨ar, a, w, h⟩ := path_of_accR X.linked accR0
    exact ⟨ar, a, w, h⟩
  · obtain ⟨ar, a, w, h⟩ := path_of_accR X.linked accR1
    exact ⟨ar, a, w, h⟩

/-- **An accepted path has a walk state at index 0.** -/
theorem tgtAt0 {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) :
    ∃ y psT lits, TgtAt X pi ci ar0 w0 0 y psT lits ∧ y.2.2.2.2 = true := by
  obtain ⟨a, w, h, -⟩ := hA
  obtain ⟨hpc, hpx, hseg, hk, ar4, w1, st, env, rd, lits, bf, ar3, br, ar5, w2, st3, ps, cur,
    tend, mem, heap, heap0, room, ar7, fo, ar8, ps1, w3, trs, al, hsr, hal, -, -, -, -, hbf, hpr, htr, -⟩ :=
    path_valid_start h
  exact ⟨_, _, lits, ⟨hpc, hpx, hseg, w1, ar3, st, env, rd, ar4, br, bf, trs, al, hsr, hal, hpr, htr, hbf, .refl⟩,
    rfl⟩

/-- An arm trace is never empty. -/
theorem armRun_ne_nil {s : opt_verify.seg.Segment} {st : Nat} {arms : List Std.U32}
    {tr : List (Nat × Nat)} (h : BeamcProofs.CertCheck.ArmsReach.ArmRun s st arms tr) :
    tr ≠ [] := by
  cases h <;> simp

/-- **Each path has an arm trace** of positive length. -/
theorem pathTrace {X : CutCtx World} (hX : IsMax X) {pi : Std.Usize}
    (hpi : pi = 0#usize ∨ pi = 1#usize) : ∃ tr, PathTrace X pi 0#usize tr ∧ 0 < tr.length := by
  obtain ⟨hf, hc, ha, hs, hb⟩ := hX
  have hpc : pi.val < X.cert.cut.paths.val.length := by
    rw [hc]; rcases hpi with rfl | rfl <;> decide
  have hsg : (0#usize : Std.Usize).val < X.segs.val.length := by rw [hs]; decide
  have hr : certcheck_mach.path_check.arms_reach_end X.segs.val[(0#usize : Std.Usize).val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) = ok true := by
    simp only [hs, hc]
    rcases hpi with rfl | rfl <;> certcheck_eval
  obtain ⟨tr, run⟩ := BeamcProofs.CertCheck.ArmsReach.arms_reach_end_sound hr
  have run' : BeamcProofs.CertCheck.ArmsReach.ArmRun X.segs.val[(0#usize : Std.Usize).val] 0
      X.cert.cut.paths.val[pi.val].g_arms.val tr := by simpa using run
  exact ⟨tr, ⟨hpc, hsg, run'⟩, List.length_pos_of_ne_nil (armRun_ne_nil run')⟩

/-- **`srcStartBlock` holds**: each path's src walk starts at block 0, the block of cut 0. -/
theorem srcStartBlock {X : CutCtx World} (hX : IsMax X) :
    ∀ (pi ci : Std.Usize) ar0 w0 (hpc : pi.val < X.cert.cut.paths.val.length),
      ci.val = 0 → Accepted X pi ci ar0 w0 → ∀ b,
      X.cert.cut.paths.val[pi.val].f_blocks.val[0]? = some b → b.val = cutBlock X 0 := by
  obtain ⟨-, hc, -, -, -⟩ := hX
  intro pi _ _ _ hpc _ _ b hb
  unfold cutBlock
  simp only [hc] at hpc hb ⊢
  have : pi.val = 0 ∨ pi.val = 1 := by
    have : (maxCert.cut.paths.val).length = 2 := rfl
    omega
  rcases this with h | h <;>
    · simp only [h] at hb
      simp [maxCert, pathCert, vec] at hb
      subst hb
      simp [maxCert, vec]

end BeamcProofs.CertCheck.Inv0Witness

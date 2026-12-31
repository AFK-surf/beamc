import BeamcProofs.CertCheck.FinishBarrierRun

/-!
# The place a barrier leaves a result in (P2)

A barrier's result comes back in a register, or in the word of a `ctx` x register: `GetException` writes its three
results there. `Place` names either, `Place.word` is the word there, and `Has` says that the walk's state holds a node
there: a register entry, or a memory fact at an address the checker reads as `ctx` plus a constant (`CtxOff`).

* `CtxOff.word`: such an address evaluates to `ctx` plus its constant;
* `WritesP.inj`: one write names one place;
* `carry_ne`: a word a collecting boundary carries is no new node and no node the state before it did not name, so
* `written_ctx`: a `ctx` word holding such a node after the barrier was written by it.
-/

namespace BeamcProofs.CertCheck.BarPlace

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.RegFile (Arena MState)
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.ApplyGcSpec (BoundaryOut)
open BeamcProofs.CertCheck.FinishBarrier (WritesReg)
open BeamcProofs.CertCheck.FinishBarrierRun
open BeamcProofs.CertCheck.Live (StateNode)
open BeamcProofs.CertCheck.SegStep (wArena_plain)

/-- A register, or the word at a constant offset of `ctx`. -/
inductive Place where
  | reg (r : Nat)
  | ctx (off : BitVec 64)

/-- The word at a place; `cx`: the address of `ctx`. -/
def Place.word (cx : BitVec 64) (R : Reads) : Place → BitVec 64
  | .reg r => R.reg r
  | .ctx off => R.mem.read64 (cx + off)

/-- The node `x` is the address `ctx + off`: `Ctx`, or `Ctx` plus or minus an immediate. -/
def CtxOff (A : WArena) (x : Nat) (off : BitVec 64) : Prop :=
  (A[x]? = some .Ctx ∧ off = 0#64) ∨
  ∃ (b k : U32) (c : U64), A[b.val]? = some .Ctx ∧ A[k.val]? = some (.Imm c) ∧
    ((A[x]? = some (.Add b k) ∧ off = BitVec.ofNat 64 c.val) ∨
      (A[x]? = some (.Sub b k) ∧ off = -BitVec.ofNat 64 c.val))

theorem CtxOff.mono {A B : WArena} (pre : A <+: B) {x : Nat} {off : BitVec 64} (h : CtxOff A x off) :
    CtxOff B x off := by
  have up := fun {i : Nat} {n : WNode} (hk : A[i]? = some n) =>
    BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hk
  rcases h with ⟨h, h0⟩ | ⟨b, k, c, hb, hk, h⟩
  · exact .inl ⟨up h, h0⟩
  · exact .inr ⟨b, k, c, up hb, up hk, h.imp (fun h => ⟨up h.1, h.2⟩) fun h => ⟨up h.1, h.2⟩⟩

theorem CtxOff.inj {A : WArena} {x : Nat} {o o' : BitVec 64} (h : CtxOff A x o) (h' : CtxOff A x o') : o = o' := by
  rcases h with ⟨h, rfl⟩ | ⟨b, k, c, -, hk, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩ <;>
    rcases h' with ⟨h', rfl⟩ | ⟨b', k', c', -, hk', ⟨h', rfl⟩ | ⟨h', rfl⟩⟩ <;>
    rw [h] at h' <;> cases h' <;>
    first
    | rfl
    | (rw [hk] at hk'; cases hk'; rfl)

/-- The address of a `ctx` x register is one. -/
theorem ctxOff_of {ar : Arena} {x : Nat} (h : CtxXNode ar x) : ∃ off, CtxOff (wArena ar) x off := by
  rcases h with h | ⟨b, k, c, h | h, hb, hk⟩
  · exact ⟨_, .inl ⟨wArena_plain h rfl, rfl⟩⟩
  · exact ⟨_, .inr ⟨b, k, c, wArena_plain hb rfl, wArena_plain hk rfl, .inl ⟨wArena_plain h rfl, rfl⟩⟩⟩
  · exact ⟨_, .inr ⟨b, k, c, wArena_plain hb rfl, wArena_plain hk rfl, .inr ⟨wArena_plain h rfl, rfl⟩⟩⟩

/-- Such an address evaluates to `ctx + off`. -/
theorem CtxOff.word {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal A E ρ) {x : Nat} {off : BitVec 64}
    (h : CtxOff A x off) : ρ x = E.ctx + off := by
  rcases h with ⟨h, rfl⟩ | ⟨b, k, c, hb, hk, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
  · rw [pv.ctx x h, BitVec.add_zero]
  · have h1 : ρ b.val = E.ctx := pv.ctx _ hb
    have h2 := pv.imm _ c hk
    have h3 : ρ x = ρ b.val + ρ k.val := pv.add x b k h
    rw [h3, h1, h2]
  · have h1 : ρ b.val = E.ctx := pv.ctx _ hb
    have h2 := pv.imm _ c hk
    have h3 : ρ x = ρ b.val - ρ k.val := pv.sub x b k h
    rw [h3, h1, h2]
    exact BitVec.sub_eq_add_neg _ _

/-- The state holds the node `x` at a place. -/
def Has (A : WArena) (st : MState) : Place → Nat → Prop
  | .reg r, x => RegHolds st r x
  | .ctx off, x => ∃ e ∈ st.mem.val, CtxOff A e.1.val off ∧ e.2.2.val = x

theorem Has.mono {A B : WArena} (pre : A <+: B) {st : MState} {p : Place} {x : Nat} (h : Has A st p x) :
    Has B st p x := by
  cases p with
  | reg r => exact h
  | ctx off =>
    obtain ⟨e, he, ha, hx⟩ := h
    exact ⟨e, he, ha.mono pre, hx⟩

theorem Has.of_reg {A : WArena} {st : MState} {e : U32 × U32} (he : e ∈ st.regs.val) :
    Has A st (.reg e.1.val) e.2.val := ⟨e, he, rfl, rfl⟩

/-- A node a place holds is one the state names. -/
theorem Has.stateNode {A : WArena} {st : MState} {p : Place} {x : Nat} (h : Has A st p x) : StateNode st x := by
  cases p with
  | reg r =>
    obtain ⟨e, he, -, hx⟩ := h
    exact .inl ⟨e, he, hx⟩
  | ctx off =>
    obtain ⟨e, he, -, hx⟩ := h
    exact .inr (.inl ⟨e, he, .inr hx⟩)

/-- Entry `j` of `ws` writes the place. -/
def WritesP (A : WArena) (ws : List SegWrite) (j : Nat) : Place → Prop
  | .reg r => WritesReg ws j r
  | .ctx off => ∃ (hj : j < ws.length) (a : U32) (wd : U8), ws[j].loc = .Mem a wd ∧ CtxOff A a.val off

/-- One write names one place. -/
theorem WritesP.inj {A : WArena} {ws : List SegWrite} {j : Nat} {p p' : Place} (h : WritesP A ws j p)
    (h' : WritesP A ws j p') : p = p' := by
  cases p with
  | reg r =>
    obtain ⟨_, r1, hl, rfl⟩ := h
    cases p' with
    | reg r' =>
      obtain ⟨_, r2, hl', rfl⟩ := h'
      rw [hl] at hl'
      cases hl'
      rfl
    | ctx off =>
      obtain ⟨_, a, wd, hl', -⟩ := h'
      rw [hl] at hl'
      cases hl'
  | ctx off =>
    obtain ⟨_, a, wd, hl, ha⟩ := h
    cases p' with
    | reg r' =>
      obtain ⟨_, r2, hl', -⟩ := h'
      rw [hl] at hl'
      cases hl'
    | ctx off' =>
      obtain ⟨_, a', wd', hl', ha'⟩ := h'
      rw [hl] at hl'
      cases hl'
      rw [ha.inj ha']

/-- **A carried word is one the state before named**, and a value node or an entry word: it is none of a barrier's
results. -/
theorem carry_ne {R : Reads} {lits : certcheck_word.Lits} {ar arA arB : Arena} {st stA stB : MState}
    {roots sv : Slice opt_verify.seg.Loc} {c : alloc.vec.Vec (U32 × U8 × U32)}
    (out : BoundaryOut R lits ar st roots sv true c true arB stB arA stA) (noB : arB.overflow = false)
    (noA : arA.overflow = false) {x : Nat} (hxB : x < arB.nodes.val.length)
    (new : ¬ StateNode stB x ∨ ∃ k, (wArena arB)[x]? = some (.Fresh k))
    (nc : ∀ k, (wArena arB)[x]? ≠ some (.Csr k)) : ∀ e ∈ c.val, e.2.2.val ≠ x := by
  obtain ⟨v, T, G, Z, Mv, Pa, C, -, -, -, -, -, hcar, -⟩ := out
  rintro e he rfl
  rcases hcar rfl e he with ⟨-, -, hwr, ad, -, -, w, hw, hv, -⟩ | ⟨-, -, ⟨r, -, -, hn⟩, -⟩ | ⟨hen, -⟩ | ⟨-, -, -, -, hfr⟩
  · rcases new with ns | ⟨k, hk⟩
    · obtain ⟨e', he', heq, -⟩ := hwr noB
      exact ns (.inr (.inl ⟨e', he', .inr (by rw [heq])⟩))
    · rw [hk] at hw
      cases hw
      simp [isValueNode] at hv
  · exact nc _ (hn noB)
  · cases hen
  · have := (hfr noA).1; omega

/-- **A `ctx` word holding, after the barrier, a node that no carried word is was written with it.** -/
theorem written_ctx {s : opt_verify.seg.Segment} {ar ar' : Arena} {st st' : MState} {step : U32}
    {results terms : Slice U32} {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite}
    {c : alloc.vec.Vec (U32 × U8 × U32)} {arA : Arena} {stA st2 st3 : MState} {v : alloc.vec.Vec U32}
    (run : FinishRun s ar st step results terms ar' st' stp ws c arA stA st2 v st3) {x : Nat}
    (nc : ∀ e ∈ c.val, e.2.2.val ≠ x) {A : WArena} {off : BitVec 64} (h : Has A st' (.ctx off) x) :
    ∃ j, ∃ (hj : j < ws.val.length), WritesP A ws.val j (.ctx off) ∧ ws.val[j].val.val = x := by
  obtain ⟨-, -, -, -, -, ⟨v1, -, est'⟩, -, -, -, -, -, mr⟩ := run
  obtain ⟨e, he, ha, rfl⟩ := h
  have he3 : e ∈ st3.mem.val := by rw [est'] at he; exact he
  rw [mr.mem] at he3
  rcases List.mem_append.mp he3 with h | h
  · exact absurd rfl (nc e h)
  · obtain ⟨j, hj, hl, hv⟩ := FinishBarrier.mem_memWrites.mp h
    exact ⟨j, hj, ⟨hj, _, _, hl, ha⟩, by rw [hv]⟩

end BeamcProofs.CertCheck.BarPlace

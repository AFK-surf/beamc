/-
# The certified build's small checker, mirrored (`mach_verify/cert.rs`), and its soundness

**Mirror layer: nothing here counts toward the scoreboard before the Bridge** (the theorem that
the extracted `check_func_cert` accepting implies these mirrors accept).

`check_func_cert` (`crates/beamc-core/src/mach_verify/cert.rs`) reads only the certificate (the
Lean `FuncCert` plus the `F0Rows` rank, by row) and the real program. This file mirrors its
helpers one function at a time, over the Lean views of its inputs (`ops : List mach.MachOp`, the
frame size and save-area bytes as naturals, the label table), and proves each row check sound for
the Lean `*RowOk` it is named after.

Integers: the Rust checks compare `u64`s whose sums are guarded against overflow by explicit
bounds (`o <= u64::MAX - 8 - save && o + 8 + save <= frame`); the mirrors keep the same guards
over naturals, so the Bridge reads each `u64` comparison as the natural one.
-/
import BeamcProofs.Sim.F0.HopRows
import BeamcProofs.Sim.F0.AbiWitness
import BeamcProofs.Sim.F0.TailDirectRow
import BeamcProofs.Top.DirectBifKey

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertCheck

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.AbiWitness
open BeamcProofs.Opt.Extracted.CoreToFullSsa (exceptionClass instrDests blockPc instrOperands
  ModuleFunctionAt programLink instrExt termBlockExt)
open MachEv MachRel
open Classical

noncomputable section

/-- `NONE` (`u32::MAX`): no boundary / unbound label / absent. -/
def NONE : Nat := 4294967295

/-! ## The certificate -/

/-- One `(id, location)` entry (`LocEntry`). -/
structure LocE where
  id : ssa.ValId
  loc : VLoc

/-- The certificate of one row (`RowCert`). -/
structure RowC where
  opAt : Nat
  retOpAt : Nat
  loc : List LocE
  locAcross : List LocE
  rank : Nat

/-- `find_loc`: the location of `id` (the Rust binary search on the ascending list; the Bridge
reads it as the first entry with that id). -/
def findLoc (ls : List LocE) (id : ssa.ValId) : Option VLoc :=
  (ls.find? (fun e => e.id.val == id.val)).map (·.loc)

theorem findLoc_mem {ls : List LocE} {id : ssa.ValId} {l : VLoc} (h : findLoc ls id = some l) :
    ∃ e ∈ ls, e.id.val = id.val ∧ e.loc = l := by
  unfold findLoc at h
  cases hf : ls.find? (fun e => e.id.val == id.val) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have mem := List.mem_of_find?_eq_some hf
    have p := List.find?_some hf
    simp only [beq_iff_eq] at p
    exact ⟨e, mem, p, h⟩

/-- A boundary (`NONE`: none). -/
def opt (k : Nat) : Option Nat := if k = NONE then none else some k

/-- The Lean certificate of a function: row `pc` is `rows[pc - base]`. -/
def toFuncCert (fn : ssa.SsaFunction) (modAtom base : Nat) (entry : List ssa.ValId)
    (rows : List RowC) : FuncCert where
  fn := fn
  modAtom := modAtom
  base := base
  entry := entry
  opAt pc := if base ≤ pc then (rows[pc - base]?).bind (fun r => opt r.opAt) else none
  retOpAt pc := if base ≤ pc then (rows[pc - base]?).bind (fun r => opt r.retOpAt) else none
  loc pc id := if base ≤ pc then (rows[pc - base]?).bind (fun r => findLoc r.loc id) else none
  locAcross pc id :=
    if base ≤ pc then (rows[pc - base]?).bind (fun r => findLoc r.locAcross id) else none

/-! ## Moves -/

/-- `is_move`. -/
def isMove : mach.MachOp → Bool
  | .MovRR .. | .MovRI .. | .Load .. | .Store .. => true
  | _ => false

/-- `moves_end`: the end of the maximal run of moves from op `k`. -/
def movesEnd (ops : List mach.MachOp) (k : Nat) : Nat :=
  if h : k < ops.length then
    if isMove ops[k] then movesEnd ops (k + 1) else k
  else k
termination_by ops.length - k

theorem le_movesEnd (ops : List mach.MachOp) (k : Nat) : k ≤ movesEnd ops k := by
  induction k using movesEnd.induct ops with
  | case1 k h hm ih => rw [movesEnd, dif_pos h, if_pos hm]; omega
  | case2 k h hm => rw [movesEnd, dif_pos h, if_neg hm]
  | case3 k h => rw [movesEnd, dif_neg h]

/-- The ops `[a, b)`. -/
def seg (ops : List mach.MachOp) (a b : Nat) : List mach.MachOp := (ops.drop a).take (b - a)

theorem seg_length {ops : List mach.MachOp} {a b : Nat} (hab : a ≤ b) (hb : b ≤ ops.length) :
    (seg ops a b).length = b - a := by
  simp [seg]; omega

theorem seg_laid {ops : List mach.MachOp} {a b : Nat} :
    ∀ i (h : i < (seg ops a b).length), ops[a + i]? = some (seg ops a b)[i] := by
  intro i h
  simp only [seg, List.getElem_take, List.getElem_drop]
  exact List.getElem?_eq_getElem _

theorem seg_mem {ops : List mach.MachOp} {a b : Nat} {op : mach.MachOp} (h : op ∈ seg ops a b) :
    ∃ i, a ≤ i ∧ i < b ∧ ops[i]? = some op := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  have hl : (seg ops a b).length ≤ b - a := by simp [seg]
  refine ⟨a + i, by omega, by omega, seg_laid i hi⟩

theorem seg_nil {ops : List mach.MachOp} (a : Nat) : seg ops a a = [] := by simp [seg]

/-- The real `ctx` x-register offsets (`abiReal`): `x_off`. -/
def xOffB (o : Nat) : Bool :=
  decide (0x68 ≤ o ∧ (o - 0x68) % 8 = 0 ∧ (o - 0x68) / 8 < 16)

theorem xOff_of {o : BitVec 64} (h : xOffB o.toNat = true) : XOff abiReal o := by
  simp only [xOffB, decide_eq_true_eq] at h
  refine ⟨(o.toNat - 0x68) / 8, by simp [abiReal]; omega, ?_⟩
  simp only [abiReal]
  omega

/-- `xe_off`: an 8-aligned byte offset of one of the `CTX_X_EXTRA_COUNT` (240) `x_extra` words. -/
def xeOffB (o : Nat) : Bool :=
  decide (o % 8 = 0 ∧ o / 8 < 240)

theorem xeOff_of {o : BitVec 64} (h : xeOffB o.toNat = true) : XeOff abiReal o := by
  simp only [xeOffB, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  simp only [xExtraCap, abiReal]
  omega

/-- `slot_in`: a frame slot below the save area of a frame under 2^31 bytes. -/
def slotInB (frame save o : Nat) : Bool :=
  decide (frame < 2 ^ 31 ∧ o ≤ 2 ^ 64 - 1 - 8 - save ∧ o + 8 + save ≤ frame)

theorem slotIn_of {arch : Arch} {prog : Prog} {g : Nat} {o : BitVec 64}
    (hframe : prog.frameSize g = frame) (hsave : saveBytes arch prog g = save)
    (h : slotInB frame save o.toNat = true) : SlotIn arch prog g o := by
  simp only [slotInB, decide_eq_true_eq] at h
  exact ⟨by omega, by omega⟩

/-- `src_ok`. -/
def srcOkB (frame save : Nat) : Src → Bool
  | .slot o => slotInB frame save o.toNat
  | .ctxw o => xOffB o.toNat
  | .xw o => xeOffB o.toNat
  | _ => true

theorem srcOk_of {arch : Arch} {prog : Prog} {g : Nat}
    (hframe : prog.frameSize g = frame) (hsave : saveBytes arch prog g = save) {s : Src}
    (h : srcOkB frame save s = true) : SrcOk arch abiReal prog g s := by
  cases s with
  | slot o => exact slotIn_of hframe hsave h
  | ctxw o => exact xOff_of h
  | xw o => exact xeOff_of h
  | _ => trivial

/-- `pinned`. -/
def pinnedB (arch : Arch) (r : Nat) : Bool :=
  decide (r = arch.spReg ∨ r = arch.ctxReg ∨ r = arch.heapReg ∨ arch.raReg = some r)

theorem not_pinned {arch : Arch} {r : Nat} (h : pinnedB arch r = false) : r ∉ pinned arch := by
  intro hm
  revert h
  simp only [pinnedB, decide_eq_false_iff_not, imp_false, Classical.not_not]
  simp only [pinned, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with hm | hm
  · rcases hm with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h1))
  · refine .inr (.inr (.inr ?_))
    cases e : arch.raReg <;> simp_all

/-- `addr_ok`. -/
def addrOkB (arch : Arch) (frame save : Nat) (b : Std.U8) (off : Std.I32) : Bool :=
  (decide (b.val = arch.spReg) && slotInB frame save (off.bv.signExtend 64).toNat) ||
    (decide (b.val = arch.ctxReg) && xOffB (off.bv.signExtend 64).toNat)

theorem addrOk_of {arch : Arch} {prog : Prog} {g : Nat}
    (hframe : prog.frameSize g = frame) (hsave : saveBytes arch prog g = save) {b : Std.U8}
    {off : Std.I32} (h : addrOkB arch frame save b off = true) : AddrOk arch abiReal prog g b off := by
  simp only [addrOkB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, slotIn_of hframe hsave h2⟩
  · exact .inr ⟨h1, xOff_of h2⟩

/-- `move_ok`. -/
def moveOkB (arch : Arch) (frame save : Nat) : mach.MachOp → Bool
  | .MovRR d s => decide (d.val < 32) && decide (s.val < 32) && !pinnedB arch d.val
  | .MovRI d _ => decide (d.val < 32) && !pinnedB arch d.val
  | .Load d b off => decide (d.val < 32) && decide (b.val < 32) && !pinnedB arch d.val &&
      addrOkB arch frame save b off
  | .Store r b off => decide (r.val < 32) && decide (b.val < 32) && addrOkB arch frame save b off
  | _ => false

theorem moveOk_of {arch : Arch} {prog : Prog} {g : Nat}
    (hframe : prog.frameSize g = frame) (hsave : saveBytes arch prog g = save) {op : mach.MachOp}
    (h : moveOkB arch frame save op = true) : MoveOk arch abiReal prog g op := by
  cases op <;> simp only [moveOkB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    reduceCtorEq] at h
  · exact ⟨h.1.1, h.1.2, not_pinned h.2⟩
  · exact ⟨h.1, not_pinned h.2⟩
  · exact ⟨h.1.1.1, h.1.1.2, not_pinned h.1.2, addrOk_of hframe hsave h.2⟩
  · exact ⟨h.1.1, h.1.2, addrOk_of hframe hsave h.2⟩

/-- `xptr_load`: a load of the `x_extra` pointer (`ctx + CTX_OFF_X_EXTRA`) into a GPR that is not
pinned; its destination. -/
def xptrB (arch : Arch) : mach.MachOp → Option Nat
  | .Load d b off =>
    if b.val = arch.ctxReg ∧ off.val = 232 ∧ d.val < 32 ∧ pinnedB arch d.val = false then some d.val
    else none
  | _ => none

/-- `xe_access`: a move of an `x_extra` word through a GPR base that is neither SP nor `ctx`; the
base. -/
def xeB (arch : Arch) : mach.MachOp → Option Nat
  | .Load d b off =>
    if d.val < 32 ∧ pinnedB arch d.val = false ∧ b.val < 32 ∧ b.val ≠ arch.spReg ∧
        b.val ≠ arch.ctxReg ∧ xeOffB (off.bv.signExtend 64).toNat = true then some b.val
    else none
  | .Store r b off =>
    if r.val < 32 ∧ b.val < 32 ∧ b.val ≠ arch.spReg ∧ b.val ≠ arch.ctxReg ∧
        xeOffB (off.bv.signExtend 64).toNat = true then some b.val
    else none
  | _ => none

/-- `moves_ok`'s test of op `k` of a run from `a`: a covered move, a load of the `x_extra` pointer,
or an `x_extra` access right after the load of its base (inside the run). -/
def moveAtB (arch : Arch) (frame save : Nat) (ops : List mach.MachOp) (a k : Nat) : Bool :=
  match ops[k]? with
  | some op =>
    moveOkB arch frame save op || (xptrB arch op).isSome ||
      (match xeB arch op with
       | some p => decide (a < k) &&
           (match ops[k - 1]? with
            | some q => decide (xptrB arch q = some p)
            | none => false)
       | none => false)
  | none => false

/-- `moves_ok from to`: `to` within the ops and every op of `[from, to)` passes `moveAtB`. -/
def movesOkB (arch : Arch) (frame save : Nat) (ops : List mach.MachOp) (a b : Nat) : Bool :=
  decide (b ≤ ops.length) && (List.range (b - a)).all (fun i => moveAtB arch frame save ops a (a + i))

theorem sext_of_val {off : Std.I32} {c : Int} (h : off.val = c) :
    off.bv.signExtend 64 = BitVec.ofInt 64 c := by
  rw [← h]; rfl

theorem xptr_of {arch : Arch} {op : mach.MachOp} {d : Nat} (h : xptrB arch op = some d) :
    XPtrLoad arch op d := by
  cases op <;> simp only [xptrB, reduceCtorEq] at h
  case Load dd b off =>
    split at h
    · rename_i c
      obtain ⟨hb, ho, hd, hp⟩ := c
      cases h
      exact ⟨rfl, hd, not_pinned hp, hb, by rw [sext_of_val ho]; rfl⟩
    · cases h

theorem xe_of {arch : Arch} {op : mach.MachOp} {p : Nat} (h : xeB arch op = some p) :
    XeAccess arch abiReal op p := by
  cases op <;> simp only [xeB, reduceCtorEq] at h
  case Load d b off =>
    split at h
    · rename_i c
      obtain ⟨hd, hp, hb, nsp, nctx, xo⟩ := c
      cases h
      exact ⟨rfl, hd, hb, not_pinned hp, nsp, nctx, xeOff_of xo⟩
    · cases h
  case Store r b off =>
    split at h
    · rename_i c
      obtain ⟨hr, hb, nsp, nctx, xo⟩ := c
      cases h
      exact ⟨rfl, hr, hb, nsp, nctx, xeOff_of xo⟩
    · cases h

theorem xptr_xe_none {arch : Arch} {op : mach.MachOp} {p d : Nat} (hx : XeAccess arch abiReal op p)
    (hp : XPtrLoad arch op d) : False := by
  cases op <;> simp only [XeAccess, XPtrLoad] at hx hp
  case Load => exact hx.2.2.2.2.2.1 hp.2.2.2.1

theorem xptr_inj {arch : Arch} {op : mach.MachOp} {d d' : Nat} (h : XPtrLoad arch op d)
    (h' : XPtrLoad arch op d') : d = d' := by
  cases op <;> simp only [XPtrLoad] at h h'
  case Load => exact h.1.symm.trans h'.1

/-- Every op of a list passes the run test at its index (the first with no op before it). -/
def OkAt (arch : Arch) (prog : Prog) (g : Nat) (L : List mach.MachOp) (i : Nat) : Prop :=
  ∃ op, L[i]? = some op ∧ (MoveOk arch abiReal prog g op ∨ (∃ d, XPtrLoad arch op d) ∨
    (∃ p, XeAccess arch abiReal op p ∧ 0 < i ∧ ∃ q, L[i - 1]? = some q ∧ XPtrLoad arch q p))

theorem okAt_tail {arch : Arch} {prog : Prog} {g : Nat} {x : mach.MachOp} {xs : List mach.MachOp}
    {i : Nat} (h : OkAt arch prog g (x :: xs) (i + 1)) (pos : 0 < i) : OkAt arch prog g xs i := by
  obtain ⟨op, hop, c⟩ := h
  refine ⟨op, by simpa using hop, ?_⟩
  rcases c with c | c | ⟨p, hx, -, q, hq, hp⟩
  · exact .inl c
  · exact .inr (.inl c)
  · refine .inr (.inr ⟨p, hx, pos, q, ?_, hp⟩)
    rw [show i + 1 - 1 = (i - 1) + 1 by omega] at hq
    simpa using hq

theorem movesOk_of_okAt {arch : Arch} {prog : Prog} {g : Nat} :
    ∀ (n : Nat) (L : List mach.MachOp), L.length = n →
      (∀ i < L.length, OkAt arch prog g L i) → MovesOk arch abiReal prog g L := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hn hall
  match L, hn, hall with
  | [], _, _ => exact .nil
  | x :: xs, hn, hall =>
    have hn' : xs.length + 1 = n := by simpa using hn
    have h0 := hall 0 (by simp)
    obtain ⟨op0, hop0, c0⟩ := h0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hop0
    subst hop0
    -- The rest from position 1 on, when its head needs no op before it.
    have restOk : ∀ (ys : List mach.MachOp) (k : Nat), ys = (x :: xs).drop k → 0 < k →
        (∀ y, ys.head? = some y → MoveOk arch abiReal prog g y ∨ ∃ d, XPtrLoad arch y d) →
        MovesOk arch abiReal prog g ys := by
      intro ys k hys hk hhead
      have hlen : ys.length < n := by rw [hys]; simp; omega
      refine ih ys.length (by omega) ys rfl fun i hi => ?_
      rcases Nat.eq_zero_or_pos i with rfl | ipos
      · obtain ⟨y, hy⟩ : ∃ y, ys[0]? = some y := ⟨ys[0], List.getElem?_eq_getElem hi⟩
        have := hhead y (by simpa [List.head?_eq_getElem?] using hy)
        rcases this with c | c
        · exact ⟨y, hy, .inl c⟩
        · exact ⟨y, hy, .inr (.inl c)⟩
      · have hk' := hall (k + i) (by rw [hys] at hi; simp at hi ⊢; omega)
        obtain ⟨op, hop, c⟩ := hk'
        have e : (x :: xs)[k + i]? = ys[i]? := by rw [hys]; simp [Nat.add_comm]
        refine ⟨op, e ▸ hop, ?_⟩
        rcases c with c | c | ⟨p, hx, -, q, hq, hp⟩
        · exact .inl c
        · exact .inr (.inl c)
        · refine .inr (.inr ⟨p, hx, ipos, q, ?_, hp⟩)
          have e2 : (x :: xs)[k + i - 1]? = ys[i - 1]? := by
            rw [hys, show k + i - 1 = k + (i - 1) by omega]; simp [Nat.add_comm]
          rw [← e2]; exact hq
    by_cases hx : ∃ d, XPtrLoad arch x d
    · obtain ⟨d, hd⟩ := hx
      match xs, hall, restOk with
      | [], _, _ => exact .ptr hd .nil
      | y :: ys, hall, restOk =>
        have h1 := hall 1 (by simp)
        obtain ⟨y', hy', c1⟩ := h1
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hy'
        subst hy'
        rcases c1 with c1 | c1 | ⟨p, hxe, -, q, hq, hp⟩
        · exact .ptr hd (restOk (y :: ys) 1 (by simp) (by omega) fun z hz => by
            simp at hz; subst hz; exact .inl c1)
        · exact .ptr hd (restOk (y :: ys) 1 (by simp) (by omega) fun z hz => by
            simp at hz; subst hz; exact .inr c1)
        · simp only [Nat.add_one_sub_one, List.getElem?_cons_zero, Option.some.injEq] at hq
          subst hq
          obtain rfl := xptr_inj hp hd
          refine .pair hd hxe (restOk ys 2 (by simp) (by omega) fun z hz => ?_)
          have h2 := hall 2 (by
            cases ys with
            | nil => simp at hz
            | cons _ _ => simp)
          obtain ⟨z', hz', c2⟩ := h2
          have ez : z' = z := by
            cases ys with
            | nil => simp at hz
            | cons w ws => simp at hz hz'; rw [← hz', hz]
          subst ez
          rcases c2 with c2 | c2 | ⟨p', -, -, q', hq', hp'⟩
          · exact .inl c2
          · exact .inr c2
          · simp at hq'; subst hq'
            exact (xptr_xe_none hxe hp').elim
    · rcases c0 with c0 | c0 | ⟨_, _, h, _⟩
      · refine .one c0 (restOk xs 1 (by simp) (by omega) fun y hy => ?_)
        cases xs with
        | nil => simp at hy
        | cons w ws =>
          simp at hy; subst hy
          obtain ⟨y', hy', c1⟩ := hall 1 (by simp)
          simp at hy'; subst hy'
          rcases c1 with c1 | c1 | ⟨p, -, -, q, hq, hp⟩
          · exact .inl c1
          · exact .inr c1
          · simp at hq; subst hq; exact (hx ⟨p, hp⟩).elim
      · exact (hx c0).elim
      · exact absurd h (by omega)

theorem movesOk_of {arch : Arch} {prog : Prog} {g : Nat} {ops : List mach.MachOp} {a b : Nat}
    (hframe : prog.frameSize g = frame) (hsave : saveBytes arch prog g = save)
    (h : movesOkB arch frame save ops a b = true) :
    b ≤ ops.length ∧ MovesOk arch abiReal prog g (seg ops a b) := by
  simp only [movesOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, movesOk_of_okAt _ _ rfl fun i hi => ?_⟩
  have hl : (seg ops a b).length ≤ b - a := by simp [seg]
  have hm := h.2 i (by omega)
  have hsi : (seg ops a b)[i]? = ops[a + i]? := by
    rw [List.getElem?_eq_getElem hi, seg_laid i hi]
  unfold moveAtB at hm
  split at hm
  · rename_i op hop
    refine ⟨op, hsi.trans hop, ?_⟩
    simp only [Bool.or_eq_true] at hm
    rcases hm with (hm | hm) | hm
    · exact .inl (moveOk_of hframe hsave hm)
    · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hm
      exact .inr (.inl ⟨d, xptr_of hd⟩)
    · split at hm
      · rename_i p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
        obtain ⟨ha, hm⟩ := hm
        split at hm
        · rename_i q hq
          simp only [decide_eq_true_eq] at hm
          refine .inr (.inr ⟨p, xe_of hp, by omega, q, ?_, xptr_of hm⟩)
          have hi' : i - 1 < (seg ops a b).length := by omega
          rw [List.getElem?_eq_getElem hi', ← seg_laid (i - 1) hi',
            show a + (i - 1) = a + i - 1 by omega, hq]
        · cases hm
      · cases hm
  · cases hm

/-! ## Frame exit, edges, labels -/

/-- `exit_ops p`: the op after the frame exit, if the ops at `p` leave the frame. -/
def exitOpsB (ops : List mach.MachOp) (frame p : Nat) : Option Nat :=
  if frame = 0 then some p
  else match ops[p]? with
    | some (.FrameExit fr) => if fr.val = frame then some (p + 1) else none
    | _ => none

theorem exitOps_of {prog : Prog} {g : Nat} {ops : List mach.MachOp} {p k : Nat}
    (hframe : prog.frameSize g = frame) (h : exitOpsB ops frame p = some k) :
    ExitOps prog g ops p k := by
  unfold exitOpsB at h
  split at h
  · exact .inl ⟨by omega, (Option.some.inj h).symm⟩
  · split at h
    · rename_i fr hfr
      split at h
      · exact .inr ⟨by omega, fr, by omega, hfr, (Option.some.inj h).symm⟩
      · cases h
    · cases h

/-- The label table (`label_at`): `l ↦` the op binding it. -/
def labelPos (labels : List Nat) (l : Nat) : Nat := labels[l]?.getD NONE

/-- The label table is the ops' (`ProgOk.labels` is checked when it is built). -/
structure LabelsOf (ops : List mach.MachOp) (labels : List Nat) : Prop where
  sound : ∀ l q, labelPos labels l = q → q ≠ NONE → ∃ l' : Std.U32, l'.val = l ∧ ops[q]? = some (.Label l')
  complete : ∀ (l : Std.U32) q, ops[q]? = some (.Label l) → labelPos labels l.val = q

/-- `edge_ops p kt`: `EdgeOps ops p kt`, and whether it is a `Jmp` (`JmpEdge`). -/
def edgeOpsB (ops : List mach.MachOp) (labels : List Nat) (p kt : Nat) : Option Bool :=
  if kt = p then some false
  else match ops[p]? with
    | some (.Label _) => if kt = p + 1 then some false else none
    | some (.Jmp l) =>
      let q := labelPos labels l.val
      if q ≠ NONE then
        (match ops[q]? with
          | some (.Label _) => if kt = q + 1 then some true else none
          | _ => none)
      else none
    | _ => none

theorem edgeOps_of {ops : List mach.MachOp} {labels : List Nat} (hl : LabelsOf ops labels)
    {p kt : Nat} {e : Bool} (h : edgeOpsB ops labels p kt = some e) :
    EdgeOps ops p kt ∧ (e = true → JmpEdge ops p kt) := by
  unfold edgeOpsB at h
  split at h
  · exact ⟨.inl (by omega), fun he => by cases h; cases he⟩
  · split at h
    · rename_i l hp
      split at h
      · exact ⟨.inr (.inl ⟨l, hp, by omega⟩), fun he => by cases h; cases he⟩
      · cases h
    · rename_i l hp
      simp only at h
      split at h
      · rename_i hq
        split at h
        · rename_i l' hq'
          split at h
          · rename_i hkt
            obtain ⟨l'', hv, hlab⟩ := hl.sound l.val _ rfl hq
            have : l'' = l := by
              apply UScalar.eq_of_val_eq; exact hv
            subst this
            have edge : JmpEdge ops p kt := ⟨l'', _, l', hp, hlab, hq', hkt⟩
            exact ⟨.inr (.inr edge), fun _ => edge⟩
          · cases h
        · cases h
      · cases h
    · cases h

/-! ## The function context (`Fx`) -/

/-- What a check reads (`Fx`): the target's `Arch`, the SSA function, the final Mach ops, the frame
and save-area bytes, the label table, the first row of each block, the certificate rows, and the
number of StackMap rows (safepoints). -/
structure Fx where
  arch : Arch
  f : ssa.SsaFunction
  ops : List mach.MachOp
  frame : Nat
  save : Nat
  labels : List Nat
  blockRow : List Nat
  rows : List RowC
  /-- The StackMap rows, as `FLoc`s. -/
  safepoints : List (List FLoc)
  /-- The function's saved-CSR mask (`saved_csr_mask`). -/
  csrMask : Nat := 0

/-- `roots_after k`: the StackMap row of the call at op `k - 1` (none for `NO_SAFEPOINT`). -/
def Fx.rootsAfter (fx : Fx) (k : Nat) : Option (List FLoc) :=
  if k = 0 then none
  else match fx.ops[k - 1]? with
    | some (.CallFunc _ sp) => if sp.val = 2 ^ 32 - 1 then none else fx.safepoints[sp.val]?
    | some (.CallRt _ sp) => if sp.val = 2 ^ 32 - 1 then none else fx.safepoints[sp.val]?
    | _ => none

/-- How `Fx` sits in the Lean program: function `g` of `prog`, its certificate
`toFuncCert fx.f modAtom base entry fx.rows`. The `stackRoots` clause is the Bridge's reading of
the StackMap table (`roots_after`). -/
structure Fits (fx : Fx) (prog : Prog) (g : Nat) : Prop where
  hops : prog.funcs[g]? = some fx.ops
  frame : prog.frameSize g = fx.frame
  save : saveBytes fx.arch prog g = fx.save
  labels : LabelsOf fx.ops fx.labels
  real : fx.arch = Arch.x86 ∨ fx.arch = Arch.a64
  roots : ∀ k rs, fx.rootsAfter k = some rs → prog.stackRoots g k = some rs
  rootsFrom : ∀ k rs, prog.stackRoots g k = some rs → rs ∈ fx.safepoints
  /-- The Rust checker stores op positions as `u32` (`op_at`, the label table, `(mend + 3) as u32`):
  it reads them as naturals only below `NONE`. -/
  small : fx.ops.length + 3 ≤ NONE
  /-- `block_row` (built by `check_func_cert`): the first row of each block. -/
  blockRow : ∀ b, b < fx.f.blocks.val.length → fx.blockRow[b]? = some (blockPc fx.f 0 b)

namespace Fx

def row (fx : Fx) (i : Nat) : Option RowC := fx.rows[i]?

/-- `op_at` (`NONE`: none). -/
def opAtR (fx : Fx) (i : Nat) : Nat :=
  match fx.row i with
  | some r => r.opAt
  | none => NONE

def rank (fx : Fx) (i : Nat) : Nat :=
  match fx.row i with
  | some r => r.rank
  | none => 0

def loc (fx : Fx) (i : Nat) (id : ssa.ValId) : Option VLoc :=
  match fx.row i with
  | some r => findLoc r.loc id
  | none => none

def tyIs (fx : Fx) (id : ssa.ValId) (ty : ssa.ValType) : Bool :=
  decide (fx.f.val_types.val[id.val]? = some ty)

def msrc (fx : Fx) (a b : Nat) (l : Src) : Src := movesSrc fx.arch (seg fx.ops a b) l

def movesOk (fx : Fx) (a b : Nat) : Bool := movesOkB fx.arch fx.frame fx.save fx.ops a b

def exitOps (fx : Fx) (p : Nat) : Option Nat := exitOpsB fx.ops fx.frame p

/-- `ra_frame`. -/
def raFrame (fx : Fx) : Bool := fx.arch.raReg.isNone || fx.frame != 0

/-- `call_cert k align`. -/
def callCert (fx : Fx) (k align : Nat) : Bool :=
  (fx.frame != 0 || fx.arch.raPush % align == 0) && (fx.rootsAfter (k + 1)).isSome

/-- `rt_align`. -/
def rtAlign (fx : Fx) : Nat := if fx.arch.raPush = 8 then 8 else 16

end Fx

variable {prog : Prog} {g : Nat} {fx : Fx} {modAtom base : Nat} {entry : List ssa.ValId}

theorem opAt_cert {i : Nat} (hk : fx.opAtR i ≠ NONE) :
    (toFuncCert fx.f modAtom base entry fx.rows).opAt (base + i) = some (fx.opAtR i) := by
  simp only [Fx.opAtR, Fx.row] at hk ⊢
  simp only [toFuncCert, Nat.le_add_right, if_true, Nat.add_sub_cancel_left]
  split at hk
  · rename_i r hr; rw [hr]; simp [opt, hk]
  · exact absurd rfl hk

theorem loc_cert {i : Nat} {id : ssa.ValId} :
    (toFuncCert fx.f modAtom base entry fx.rows).loc (base + i) id = fx.loc i id := by
  simp only [Fx.loc, Fx.row, toFuncCert, Nat.le_add_right, if_true, Nat.add_sub_cancel_left]
  split <;> rename_i h <;> simp [h]

theorem tyIs_of {id : ssa.ValId} {ty : ssa.ValType} (h : fx.tyIs id ty = true) :
    SsaSym.TyIs (toFuncCert fx.f modAtom base entry fx.rows).fn id ty := by
  simp only [Fx.tyIs, decide_eq_true_eq] at h
  exact h

theorem raFrame_of (fits : Fits fx prog g) (h : fx.raFrame = true) :
    ∀ r, fx.arch.raReg = some r → prog.frameSize g ≠ 0 := by
  intro r hr
  simp only [Fx.raFrame, Bool.or_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, ne_eq] at h
  rw [fits.frame]
  rcases h with h | h
  · rw [h] at hr; cases hr
  · exact h

theorem callCert_of {W : Type} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (fits : Fits fx prog g) {k : Nat} {c : Callee} {align : Nat}
    (halign : fx.arch.callAlign c = align) (h8 : align = 8 ∨ align = 16)
    (h : fx.callCert k align = true) :
    CallCert fx.arch prog (abiTable (W := W) fx.arch thunkOf unpack exportOf) g k c := by
  simp only [Fx.callCert, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨hf, hr⟩ := h
  refine ⟨by rw [halign]; exact h8, fun h0 => ?_, fun _ => ?_⟩
  · rw [fits.frame] at h0
    rw [halign]
    rcases hf with hf | hf
    · exact absurd h0 hf
    · exact hf
  · obtain ⟨rs, hrs⟩ := Option.isSome_iff_exists.mp hr
    rw [fits.roots _ _ hrs]; rfl

/-! ## `return` -/

/-- `return_row`. -/
def returnRow (fx : Fx) (i : Nat) (vs : List ssa.ValId) : Bool :=
  match vs with
  | [v] =>
    fx.tyIs v .Term &&
      match fx.loc i v, fx.exitOps (movesEnd fx.ops (fx.opAtR i)) with
      | some l, some kret =>
        fx.movesOk (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) &&
          decide (fx.msrc (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) (.reg fx.arch.retReg) =
            Src.ofVLoc l) &&
          decide (fx.ops[kret]? = some .Ret)
      | _, _ => false
  | _ => false

theorem returnRowOk_of (fits : Fits fx prog g) {i : Nat} {v : ssa.ValId}
    (hk : fx.opAtR i ≠ NONE) (h : returnRow fx i [v] = true) :
    ReturnRowOk fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows) (base + i) v := by
  simp only [returnRow, Bool.and_eq_true] at h
  obtain ⟨hty, h⟩ := h
  split at h
  · rename_i l kret hl hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hmo, hsrc⟩, hret⟩ := h
    obtain ⟨hlen, mok⟩ := movesOk_of fits.frame fits.save hmo
    have hle := le_movesEnd fx.ops (fx.opAtR i)
    refine ⟨tyIs_of hty, fx.ops, fx.opAtR i, seg fx.ops (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)),
      l, kret, fits.hops, opAt_cert hk, seg_laid, mok, by rw [loc_cert]; exact hl, hsrc, ?_, hret⟩
    rw [seg_length hle hlen, show fx.opAtR i + (movesEnd fx.ops (fx.opAtR i) - fx.opAtR i) =
      movesEnd fx.ops (fx.opAtR i) by omega]
    exact exitOps_of fits.frame hx
  · cases h

/-! ## `raise` -/

/-- The shared tail after `poste` (`raise_row`): `Jmp l` to a bound `Label`, the tail starting
after it and running to the end of its moves; else no tail. -/
def Fx.tailOf (fx : Fx) (poste : Nat) : Nat × Nat :=
  match fx.ops[poste]? with
  | some (.Jmp l) =>
    if labelPos fx.labels l.val ≠ NONE then
      (match fx.ops[labelPos fx.labels l.val]? with
        | some (.Label _) =>
          (labelPos fx.labels l.val + 1, movesEnd fx.ops (labelPos fx.labels l.val + 1))
        | _ => (poste, poste))
    else (poste, poste)
  | _ => (poste, poste)

theorem tailOf_edge (fits : Fits fx prog g) (poste : Nat) :
    EdgeOps fx.ops poste (fx.tailOf poste).1 ∧ (fx.tailOf poste).1 ≤ (fx.tailOf poste).2 := by
  unfold Fx.tailOf
  split
  · rename_i l hp
    split
    · rename_i hq
      split
      · rename_i l' hq'
        obtain ⟨l'', hv, hlab⟩ := fits.labels.sound l.val _ rfl hq
        have : l'' = l := UScalar.eq_of_val_eq hv
        subst this
        exact ⟨.inr (.inr ⟨l'', _, l', hp, hlab, hq', rfl⟩), le_movesEnd _ _⟩
      · exact ⟨.inl rfl, le_refl _⟩
    · exact ⟨.inl rfl, le_refl _⟩
  · exact ⟨.inl rfl, le_refl _⟩

/-- `raise_row`'s `R(0)` condition. -/
def raiseRetOk (fx : Fx) (post poste tail taile : Nat) : Bool :=
  decide (fx.msrc tail taile (.reg fx.arch.retReg) = .imm theNonValue) ||
    (decide (fx.msrc tail taile (.reg fx.arch.retReg) = .reg fx.arch.retReg) &&
      (decide (fx.msrc post poste (.reg fx.arch.retReg) = .reg fx.arch.retReg) ||
        decide (fx.msrc post poste (.reg fx.arch.retReg) = .imm theNonValue)))

/-- `raise_row` (`cls` the tag, `class` in Rust). -/
def raiseRow (fx : Fx) (i cls : Nat) (reason : ssa.ValId) : Bool :=
  decide (1 ≤ cls ∧ cls ≤ 3) && fx.tyIs reason .Term && fx.raFrame &&
    match fx.ops[movesEnd fx.ops (fx.opAtR i)]? with
    | some (.CallRt .Raise _) =>
      match fx.exitOps (fx.tailOf (movesEnd fx.ops (movesEnd fx.ops (fx.opAtR i) + 1))).2,
          fx.loc i reason, fx.arch.cArgs[1]?, fx.arch.cArgs[2]? with
      | some kret, some l, some a1, some a2 =>
        fx.movesOk (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) &&
          fx.movesOk (movesEnd fx.ops (fx.opAtR i) + 1)
            (movesEnd fx.ops (movesEnd fx.ops (fx.opAtR i) + 1)) &&
          fx.movesOk (fx.tailOf (movesEnd fx.ops (movesEnd fx.ops (fx.opAtR i) + 1))).1
            (fx.tailOf (movesEnd fx.ops (movesEnd fx.ops (fx.opAtR i) + 1))).2 &&
          decide (fx.ops[kret]? = some .Ret) &&
          decide (fx.msrc (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) (.reg a1) =
            .imm (BitVec.ofNat 64 cls)) &&
          decide (fx.msrc (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) (.reg a2) = Src.ofVLoc l) &&
          raiseRetOk fx (movesEnd fx.ops (fx.opAtR i) + 1)
            (movesEnd fx.ops (movesEnd fx.ops (fx.opAtR i) + 1))
            (fx.tailOf (movesEnd fx.ops (movesEnd fx.ops (fx.opAtR i) + 1))).1
            (fx.tailOf (movesEnd fx.ops (movesEnd fx.ops (fx.opAtR i) + 1))).2 &&
          fx.callCert (movesEnd fx.ops (fx.opAtR i)) fx.rtAlign
      | _, _, _, _ => false
    | _ => false

theorem excClassOf_tag {tag : U64} {c : ExcClass} (hc : exceptionClass tag = some c) :
    abiReal.excClassOf (BitVec.ofNat 64 tag.val) = some c := by
  have h := hc
  simp only [exceptionClass] at h
  split at h <;> (try cases h) <;> rename_i hv <;> simp [abiReal, hv]

theorem rtAlign_raise (fits : Fits fx prog g) :
    fx.arch.callAlign (.rt .Raise) = fx.rtAlign ∧ (fx.rtAlign = 8 ∨ fx.rtAlign = 16) := by
  rcases fits.real with h | h <;> simp [Fx.rtAlign, h, Arch.x86, Arch.a64]

theorem raiseRowOk_of {W : Type} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (fits : Fits fx prog g) {i : Nat} {tag : U64} {c : ExcClass} {reason : ssa.ValId}
    (hk : fx.opAtR i ≠ NONE) (hc : exceptionClass tag = some c)
    (h : raiseRow fx i tag.val reason = true) :
    RaiseRowOk fx.arch abiReal prog (abiTable (W := W) fx.arch thunkOf unpack exportOf) g
      (toFuncCert fx.f modAtom base entry fx.rows) (base + i) c reason := by
  simp only [raiseRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hcls, hty⟩, hra⟩, h⟩ := h
  -- names
  generalize hkdef : fx.opAtR i = k at h hk
  generalize hpe : movesEnd fx.ops k = pe at h
  generalize hpo : movesEnd fx.ops (pe + 1) = poste at h
  generalize htt : fx.tailOf poste = tt at h
  obtain ⟨tail, taile⟩ := tt
  have hkpe : k ≤ pe := hpe ▸ le_movesEnd _ _
  have hpost : pe + 1 ≤ poste := hpo ▸ le_movesEnd _ _
  obtain ⟨edge, htail⟩ := tailOf_edge fits poste
  rw [htt] at edge htail
  split at h
  · rename_i sym hcall
    split at h
    · rename_i kret l a1 a2 hx hl ha1 ha2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hm1, hm2⟩, hm3⟩, hret⟩, hs1⟩, hs2⟩, hrok⟩, hcc⟩ := h
      obtain ⟨hl1, mok1⟩ := movesOk_of fits.frame fits.save hm1
      obtain ⟨hl2, mok2⟩ := movesOk_of fits.frame fits.save hm2
      obtain ⟨hl3, mok3⟩ := movesOk_of fits.frame fits.save hm3
      have len1 := seg_length hkpe hl1
      have len2 := seg_length hpost hl2
      have len3 := seg_length htail hl3
      obtain ⟨al, al8⟩ := rtAlign_raise fits
      refine ⟨⟨fx.ops, k, seg fx.ops k pe, seg fx.ops (pe + 1) poste, seg fx.ops tail taile, a1, a2, l,
        sym, tail, kret, fits.hops, by rw [← hkdef]; exact opAt_cert (hkdef ▸ hk), seg_laid, mok1,
        by rw [len1, show k + (pe - k) = pe by omega]; exact hcall, ?_, mok2, ?_, seg_laid, mok3, ?_,
        hret, ha1, ha2, ⟨BitVec.ofNat 64 tag.val, hs1, excClassOf_tag hc, ?_⟩,
        by rw [loc_cert]; exact hl, hs2, ?_, ?_⟩, tyIs_of hty, raFrame_of fits hra⟩
      · intro j hj
        rw [len1, show k + (pe - k) + 1 + j = (pe + 1) + j by omega]
        exact seg_laid j hj
      · rw [len1, len2, show k + (pe - k) + 1 + (poste - (pe + 1)) = poste by omega]; exact edge
      · rw [len3, show tail + (taile - tail) = taile by omega]; exact exitOps_of fits.frame hx
      · intro h0
        have : (BitVec.ofNat 64 tag.val).toNat = tag.val := by
          rw [BitVec.toNat_ofNat]; omega
        rw [h0] at this; simp at this; omega
      · simp only [raiseRetOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hrok
        exact hrok
      · rw [len1, show k + (pe - k) = pe by omega]
        exact callCert_of fits al al8 hcc
    · simp at h
  · simp at h

/-! ## `line` / `const` -/

theorem opAt_cert' (j : Nat) :
    (toFuncCert fx.f modAtom base entry fx.rows).opAt (base + j) = opt (fx.opAtR j) := by
  simp only [Fx.opAtR, Fx.row, toFuncCert, Nat.le_add_right, if_true, Nat.add_sub_cancel_left]
  split <;> rename_i h <;> simp [h, opt, NONE]

/-- `const_dst`. -/
def constDst : ssa.SsaInstr → Option ssa.ValId
  | .ConstSmall d _ | .ConstAtom d _ | .ConstNil d => some d
  | _ => none

/-- `const_typed`. -/
def constTyped (f : ssa.SsaFunction) : ssa.SsaInstr → Bool
  | .ConstSmall d _ => decide (SsaSym.TyIs f d .Term) || decide (SsaSym.TyIs f d .I64)
  | .ConstAtom d _ | .ConstNil d => decide (SsaSym.TyIs f d .Term)
  | _ => false

def isLine : ssa.SsaInstr → Bool
  | .Line _ => true
  | _ => false

/-- The check of one entry of the next row's locations (`silent_row`'s loop body). -/
def silentLocOk (fx : Fx) (i : Nat) (ins : ssa.SsaInstr) (e : LocE) : Bool :=
  match constDst ins with
  | some d =>
    if d.val = e.id.val then
      (match e.loc with
        | .imm w => decide (ImmFor fx.f ins w)
        | _ => false)
    else decide (fx.loc i e.id = some e.loc)
  | none => decide (fx.loc i e.id = some e.loc)

/-- `silent_row`. -/
def silentRow (fx : Fx) (i : Nat) (ins : ssa.SsaInstr) : Bool :=
  (isLine ins || (constDst ins).isSome) && (isLine ins || constTyped fx.f ins) &&
    decide (fx.opAtR (i + 1) = fx.opAtR i) && decide (fx.rank (i + 1) < fx.rank i) &&
    match fx.row (i + 1) with
    | some r2 => r2.loc.all (silentLocOk fx i ins)
    | none => false

theorem silentRowOk_of {i : Nat} {ins : ssa.SsaInstr} (h : silentRow fx i ins = true) :
    SilentRowOk (toFuncCert fx.f modAtom base entry fx.rows) (base + i) ins ∧
      fx.rank (i + 1) < fx.rank i ∧
      (isLine ins = false → ∀ sigs, SsaSym.RowTyped sigs fx.f ins) := by
  simp only [silentRow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hform, htyped⟩, hop⟩, hrank⟩, h⟩ := h
  split at h
  · rename_i r2 hr2
    simp only [List.all_eq_true] at h
    -- the next row's locations
    have next : ∀ id l, (toFuncCert fx.f modAtom base entry fx.rows).loc (base + i + 1) id = some l →
        ∃ e ∈ r2.loc, e.id = id ∧ e.loc = l := by
      intro id l hl
      rw [show base + i + 1 = base + (i + 1) by omega, loc_cert] at hl
      simp only [Fx.loc, Fx.row] at hl hr2
      rw [hr2] at hl
      obtain ⟨e, he, hid, hloc⟩ := findLoc_mem hl
      exact ⟨e, he, UScalar.eq_of_val_eq hid, hloc⟩
    refine ⟨⟨?form, ?empty, ?keep, ?imm⟩, hrank, ?typed⟩
    · rcases hform with h1 | h1 <;> cases ins <;> simp_all [isLine, constDst, SilentForm]
    · rw [show base + i + 1 = base + (i + 1) by omega, opAt_cert', opAt_cert', hop]
    · intro id l hnot hl
      obtain ⟨e, he, rfl, rfl⟩ := next id l hl
      have hc := h e he
      rw [loc_cert]
      simp only [silentLocOk] at hc
      split at hc
      · rename_i d hd
        split at hc
        · rename_i hv
          have : d = e.id := UScalar.eq_of_val_eq hv
          subst this
          exfalso; apply hnot
          cases ins <;> simp_all [isLine, constDst, instrDests]
        · simpa using hc
      · simpa using hc
    · intro d hd l hl
      obtain ⟨e, he, rfl, rfl⟩ := next d l hl
      have hc := h e he
      simp only [silentLocOk] at hc
      have hdst : constDst ins = some e.id := by
        cases ins <;> simp_all [isLine, constDst, instrDests]
      rw [hdst] at hc
      simp only [if_true] at hc
      split at hc
      · rename_i w hw
        exact ⟨w, hw, show ImmFor fx.f ins w by simpa using hc⟩
      · cases hc
    · intro hl sigs
      rcases htyped with h1 | h1
      · rw [hl] at h1; cases h1
      · cases ins <;> simp only [constTyped, Bool.or_eq_true, decide_eq_true_eq,
          reduceCtorEq] at h1
        · rcases h1 with h1 | h1
          · exact ⟨_, .inl rfl, h1⟩
          · exact ⟨_, .inr rfl, h1⟩
        · exact h1
        · exact h1
  · cases h

/-! ## `const_lit` -/

/-- `lit_loc_ok` at the destination. -/
def litLocDst (d : Nat) (e : LocE) : Bool := decide (Src.ofVLoc e.loc = .reg d)

/-- `lit_loc_ok` at another value. -/
def litLocOther (fx : Fx) (i k m d : Nat) (e : LocE) : Bool :=
  srcOkB fx.frame fx.save (Src.ofVLoc e.loc) && !decide (Src.ofVLoc e.loc = .reg d) &&
    match fx.loc i e.id with
    | some l => decide (fx.msrc k m (Src.ofVLoc e.loc) = Src.ofVLoc l)
    | none => false

/-- `lit_loc_ok`. -/
def litLocOk (fx : Fx) (i k m d : Nat) (dst : ssa.ValId) (e : LocE) : Bool :=
  bif e.id.val == dst.val then litLocDst d e else litLocOther fx i k m d e

/-- `lit_row` without its literal admission (`lit_admitted`, read by the Bridge on its own). -/
def litRow (fx : Fx) (i : Nat) (dst : ssa.ValId) (lit : Nat) : Bool :=
  fx.tyIs dst .Term &&
    match fx.ops[movesEnd fx.ops (fx.opAtR i)]? with
    | some (.LeaSym d (.Literal n)) =>
      decide (n.val = lit) && decide (d.val < 32) && !pinnedB fx.arch d.val &&
        fx.movesOk (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) &&
        decide (fx.opAtR (i + 1) = movesEnd fx.ops (fx.opAtR i) + 1) &&
        (match fx.row (i + 1) with
          | some r2 => r2.loc.all
              (litLocOk fx i (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) d.val dst)
          | none => false)
    | _ => false

theorem src_ofVLoc_reg {l : VLoc} {r : Nat} (h : Src.ofVLoc l = .reg r) : l = .at (.reg r) := by
  rcases l with (r' | off) | w <;> simp [Src.ofVLoc] at h
  subst h; rfl

theorem litRowOk_of (fits : Fits fx prog g) {i : Nat} {dst : ssa.ValId} {lit : Nat}
    (hk : fx.opAtR i ≠ NONE) (h : litRow fx i dst lit = true) :
    LitRowOk fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows) (base + i) dst lit ∧
      SsaSym.TyIs fx.f dst .Term := by
  simp only [litRow, Bool.and_eq_true] at h
  obtain ⟨hty, h⟩ := h
  refine ⟨⟨?_⟩, tyIs_of (modAtom := modAtom) (base := base) (entry := entry) hty⟩
  split at h
  · rename_i d n hlea
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨hn, hgpr⟩, hpin⟩, hmo⟩, hnext⟩, hlocs⟩ := h
    obtain ⟨hl, mok⟩ := movesOk_of fits.frame fits.save hmo
    have hle := le_movesEnd fx.ops (fx.opAtR i)
    have len := seg_length hle hl
    have hlt : movesEnd fx.ops (fx.opAtR i) < fx.ops.length := by
      have := (List.getElem?_eq_some_iff.mp hlea).1; exact this
    have hk1 : fx.opAtR (i + 1) ≠ NONE := by
      rw [hnext]; have := fits.small; omega
    split at hlocs
    · rename_i r2 hr2
      simp only [List.all_eq_true] at hlocs
      refine ⟨fx.ops, fx.opAtR i, seg fx.ops (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)), d,
        fits.hops, opAt_cert hk, seg_laid, mok,
        ⟨n, hn, by rw [len, show fx.opAtR i + (movesEnd fx.ops (fx.opAtR i) - fx.opAtR i) =
          movesEnd fx.ops (fx.opAtR i) by omega]; exact hlea⟩,
        hgpr, not_pinned hpin, ?_, ?_, ?_⟩
      · rw [show base + i + 1 = base + (i + 1) by omega, opAt_cert hk1, hnext, len]
        congr 1; omega
      · intro l' hl'
        rw [show base + i + 1 = base + (i + 1) by omega, loc_cert] at hl'
        simp only [Fx.loc, Fx.row] at hl' hr2
        rw [hr2] at hl'
        obtain ⟨e, he, hid, hloc⟩ := findLoc_mem hl'
        subst hloc
        have hc := hlocs e he
        have hb : (e.id.val == dst.val) = true := by simp [hid]
        simp only [litLocOk, hb, cond_true, litLocDst, decide_eq_true_eq] at hc
        exact src_ofVLoc_reg hc
      · intro id l' hne hl'
        rw [show base + i + 1 = base + (i + 1) by omega, loc_cert] at hl'
        simp only [Fx.loc, Fx.row] at hl' hr2
        rw [hr2] at hl'
        obtain ⟨e, he, hid, hloc⟩ := findLoc_mem hl'
        have hid' : e.id = id := UScalar.eq_of_val_eq hid
        subst hid' hloc
        have hc := hlocs e he
        have hne' : ¬ e.id.val = dst.val := fun x => hne (UScalar.eq_of_val_eq x)
        have hb : (e.id.val == dst.val) = false := by simp [hne']
        simp only [litLocOk, hb, cond_false, litLocOther, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at hc
        obtain ⟨⟨hsrc, hnd⟩, hc⟩ := hc
        split at hc
        · rename_i l hl
          simp only [decide_eq_true_eq] at hc
          exact ⟨srcOk_of fits.frame fits.save hsrc, hnd, l, hc, by rw [loc_cert]; exact hl⟩
        · cases hc
    · cases hlocs
  · cases h

/-! ## `cons_get` -/

/-- `cons_row`: moves, then `Load d, [b, consOff tail]` as the row's last op, `b` holding the list
after the moves, and the next row's locations as `lit_loc_ok` (the load's `d` for the `Load`'s). -/
def consRow (fx : Fx) (i : Nat) (dst list : ssa.ValId) (tail : Bool) : Bool :=
  fx.tyIs dst .Term && fx.tyIs list .Term &&
    decide (fx.opAtR i < fx.opAtR (i + 1)) && decide (fx.opAtR (i + 1) ≤ fx.ops.length) &&
    match fx.ops[fx.opAtR (i + 1) - 1]? with
    | some (.Load d b off) =>
      decide (off.val = consOff tail) && decide (d.val < 32) && decide (b.val < 32) &&
        !pinnedB fx.arch d.val && srcOkB fx.frame fx.save (.reg b.val) &&
        fx.movesOk (fx.opAtR i) (fx.opAtR (i + 1) - 1) &&
        (match fx.loc i list with
          | some l => decide (fx.msrc (fx.opAtR i) (fx.opAtR (i + 1) - 1) (.reg b.val) = Src.ofVLoc l)
          | none => false) &&
        (match fx.row (i + 1) with
          | some r2 => r2.loc.all (litLocOk fx i (fx.opAtR i) (fx.opAtR (i + 1) - 1) d.val dst)
          | none => false)
    | _ => false

theorem consRowOk_of (fits : Fits fx prog g) {i : Nat} {dst list : ssa.ValId} {tail : Bool}
    (hk : fx.opAtR i ≠ NONE) (h : consRow fx i dst list tail = true) :
    ConsRowOk fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows) (base + i) dst
      list tail := by
  simp only [consRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hty, -⟩, hlt⟩, hle⟩, h⟩ := h
  refine ⟨?_⟩
  split at h
  · rename_i d b off hload
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hoff, hgd⟩, hgb⟩, hpin⟩, hsrcB⟩, hmo⟩, hbase⟩, hlocs⟩ := h
    obtain ⟨hl, mok⟩ := movesOk_of fits.frame fits.save hmo
    have hkm : fx.opAtR i ≤ fx.opAtR (i + 1) - 1 := by omega
    have len := seg_length hkm hl
    have hk1 : fx.opAtR (i + 1) ≠ NONE := by
      have := fits.small; omega
    have hend : fx.opAtR i + (fx.opAtR (i + 1) - 1 - fx.opAtR i) = fx.opAtR (i + 1) - 1 := by omega
    split at hbase
    · rename_i lL hlL
      simp only [decide_eq_true_eq] at hbase
      split at hlocs
      · rename_i r2 hr2
        simp only [List.all_eq_true] at hlocs
        refine ⟨fx.ops, fx.opAtR i, seg fx.ops (fx.opAtR i) (fx.opAtR (i + 1) - 1), d, b, off,
          fits.hops, opAt_cert hk, seg_laid, mok,
          by rw [len, hend]; exact hload, hoff, hgd, hgb, not_pinned hpin,
          srcOk_of fits.frame fits.save hsrcB, ?_, ⟨lL, by rw [loc_cert]; exact hlL, hbase⟩,
          tyIs_of (modAtom := modAtom) (base := base) (entry := entry) hty, ?_, ?_⟩
        · rw [show base + i + 1 = base + (i + 1) by omega, opAt_cert hk1, len]
          congr 1; omega
        · intro l' hl'
          rw [show base + i + 1 = base + (i + 1) by omega, loc_cert] at hl'
          simp only [Fx.loc, Fx.row] at hl' hr2
          rw [hr2] at hl'
          obtain ⟨e, he, hid, hloc⟩ := findLoc_mem hl'
          subst hloc
          have hc := hlocs e he
          have hb : (e.id.val == dst.val) = true := by simp [hid]
          simp only [litLocOk, hb, cond_true, litLocDst, decide_eq_true_eq] at hc
          exact src_ofVLoc_reg hc
        · intro id l' hne hl'
          rw [show base + i + 1 = base + (i + 1) by omega, loc_cert] at hl'
          simp only [Fx.loc, Fx.row] at hl' hr2
          rw [hr2] at hl'
          obtain ⟨e, he, hid, hloc⟩ := findLoc_mem hl'
          have hid' : e.id = id := UScalar.eq_of_val_eq hid
          subst hid' hloc
          have hc := hlocs e he
          have hne' : ¬ e.id.val = dst.val := fun x => hne (UScalar.eq_of_val_eq x)
          have hb : (e.id.val == dst.val) = false := by simp [hne']
          simp only [litLocOk, hb, cond_false, litLocOther, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not] at hc
          obtain ⟨⟨hsrc, hnd⟩, hc⟩ := hc
          split at hc
          · rename_i l hl
            simp only [decide_eq_true_eq] at hc
            exact ⟨srcOk_of fits.frame fits.save hsrc, hnd, l, hc, by rw [loc_cert]; exact hl⟩
          · cases hc
      · cases hlocs
    · cases hbase
  · cases h

def rankFn (fx : Fx) (base : Nat) (pc : Nat) : Nat := fx.rank (pc - base)

/-! ## `jump` -/

/-- `index_of` (`none`: absent): the first position of `v`. -/
def indexOf (vs : List ssa.ValId) (v : ssa.ValId) : Option Nat := vs.findIdx? (fun x => x.val == v.val)

theorem indexOf_none {vs : List ssa.ValId} {v : ssa.ValId} (h : indexOf vs v = none) : v ∉ vs := by
  intro hm
  simp only [indexOf, List.findIdx?_eq_none_iff] at h
  have := h v hm
  simp at this

theorem indexOf_some {vs : List ssa.ValId} {v : ssa.ValId} {j : Nat} (h : indexOf vs v = some j) :
    vs[j]? = some v := by
  simp only [indexOf] at h
  obtain ⟨hj, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  simp only [beq_iff_eq] at hp
  rw [List.getElem?_eq_getElem hj, UScalar.eq_of_val_eq hp]

/-- `nodup`. -/
def nodupB (vs : List ssa.ValId) : Bool :=
  (List.range vs.length).all fun i => (List.range vs.length).all fun j =>
    decide (i < j → (vs[i]?.map (·.val)) ≠ (vs[j]?.map (·.val)))

theorem nodup_of {vs : List ssa.ValId} (h : nodupB vs = true) : vs.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  simp only [List.get_eq_getElem] at hij
  simp only [nodupB, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  simp only [Fin.mk.injEq]
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd (by simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, hij])
      (h i hi j hj hlt)
  · exact heq
  · exact absurd (by simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, hij])
      (h j hj i hi hgt)

/-- `arg_typed`. -/
def argTyped (fx : Fx) (params : List ssa.ValId) (j : Nat) (a : ssa.ValId) : Bool :=
  match params[j]? with
  | some p =>
    (match fx.f.val_types.val[a.val]? with
      | some t => decide (fx.f.val_types.val[p.val]? = some t)
      | none => false)
  | none => false

theorem args_typed_of {params args : List ssa.ValId} (hlen : params.length = args.length)
    (htyped : ∀ j < args.length, (match args[j]? with
      | some a => argTyped fx params j a
      | none => false) = true) :
    List.Forall₂ (fun a p => ∃ ty, SsaSym.TyIs fx.f a ty ∧ SsaSym.TyIs fx.f p ty) args params := by
  rw [List.forall₂_iff_get]
  refine ⟨hlen.symm, fun j h1 h2 => ?_⟩
  have hj := htyped j h1
  simp only [List.get_eq_getElem, List.getElem?_eq_getElem h1] at hj ⊢
  simp only [argTyped, List.getElem?_eq_getElem h2] at hj
  split at hj
  · rename_i t ht
    simp only [decide_eq_true_eq] at hj
    exact ⟨t, ht, hj⟩
  · cases hj

/-- `jump_loc_ok`. -/
def jumpLocOk (fx : Fx) (i k m : Nat) (params args : List ssa.ValId) (e : LocE) : Bool :=
  srcOkB fx.frame fx.save (Src.ofVLoc e.loc) &&
    match (match indexOf params e.id with
        | none => some e.id
        | some j => args[j]?) with
    | some id => (match fx.loc i id with
        | some l => decide (fx.msrc k m (Src.ofVLoc e.loc) = Src.ofVLoc l)
        | none => false)
    | none => false

/-- `jump_row`'s moves' end `m`: the maximal run when edge ops follow it, else (falling through
into the target) the target's boundary inside the run. -/
def jumpM (fx : Fx) (k kt : Nat) : Option Nat :=
  match edgeOpsB fx.ops fx.labels (movesEnd fx.ops k) kt with
  | some _ => some (movesEnd fx.ops k)
  | none => if k ≤ kt ∧ kt ≤ movesEnd fx.ops k then some kt else none

theorem jumpM_spec (fits : Fits fx prog g) {k kt m : Nat} (h : jumpM fx k kt = some m) :
    k ≤ m ∧ m ≤ movesEnd fx.ops k ∧ EdgeOps fx.ops m kt := by
  have hkm := le_movesEnd fx.ops k
  unfold jumpM at h
  split at h
  · rename_i e he
    cases h
    exact ⟨hkm, le_refl _, (edgeOps_of fits.labels he).1⟩
  · split at h
    · rename_i hin
      cases h
      exact ⟨hin.1, hin.2, .inl rfl⟩
    · cases h

/-- `jump_row` (`params` the target block's parameters, `tpc` its first row). -/
def jumpRow (fx : Fx) (i : Nat) (params args : List ssa.ValId) (tpc : Nat) : Bool :=
  decide (params.length = args.length) && nodupB params &&
    (List.range args.length).all (fun j => match args[j]? with
      | some a => argTyped fx params j a
      | none => false) &&
    decide (fx.opAtR tpc ≠ NONE) &&
    match jumpM fx (fx.opAtR i) (fx.opAtR tpc) with
    | some m =>
      fx.movesOk (fx.opAtR i) m &&
        (!(decide (m = fx.opAtR i ∧ fx.opAtR tpc = fx.opAtR i)) || decide (fx.rank tpc < fx.rank i)) &&
        (match fx.row tpc with
          | some r2 => r2.loc.all (jumpLocOk fx i (fx.opAtR i) m params args)
          | none => false)
    | none => false

theorem jumpRowOk_of (fits : Fits fx prog g) {i tpc : Nat} {params args : List ssa.ValId}
    (hk : fx.opAtR i ≠ NONE) (h : jumpRow fx i params args tpc = true) :
    ∃ empty, JumpRowOk fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows) (base + i)
        params args (base + tpc) empty ∧ params.Nodup ∧
      List.Forall₂ (fun a p => ∃ ty, SsaSym.TyIs fx.f a ty ∧ SsaSym.TyIs fx.f p ty) args params ∧
      (empty = true → fx.rank tpc < fx.rank i) := by
  simp only [jumpRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hlen, hnd⟩, htyped⟩, hkt⟩, h⟩ := h
  split at h
  · rename_i m hm
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at h
    obtain ⟨⟨hmo, hrank⟩, hlocs⟩ := h
    obtain ⟨hkm, -, edge⟩ := jumpM_spec fits hm
    obtain ⟨hl, mok⟩ := movesOk_of fits.frame fits.save hmo
    have len := seg_length hkm hl
    split at hlocs
    · rename_i r2 hr2
      simp only [List.all_eq_true] at hlocs
      refine ⟨decide (m = fx.opAtR i ∧ fx.opAtR tpc = fx.opAtR i), ⟨fx.ops, fx.opAtR i,
        seg fx.ops (fx.opAtR i) m, fx.opAtR tpc, fits.hops, opAt_cert hk, seg_laid, mok,
        by rw [len, show fx.opAtR i + (m - fx.opAtR i) = m by omega]; exact edge, opAt_cert hkt,
        ?_, ?_, ?_⟩, nodup_of hnd, ?_, ?_⟩
      · intro he
        simp only [decide_eq_true_eq] at he
        obtain ⟨h1, h2⟩ := he
        subst h1
        exact ⟨seg_nil _, h2⟩
      · intro he
        simp only [decide_eq_false_iff_not, not_and] at he
        by_cases hmk : m = fx.opAtR i
        · right; left
          rw [len, hmk, Nat.sub_self, Nat.add_zero]
          exact he hmk
        · left
          intro hn
          have := congrArg List.length hn
          rw [len] at this
          simp at this
          omega
      · intro id l' hl'
        rw [loc_cert] at hl'
        simp only [Fx.loc, Fx.row] at hl' hr2
        rw [hr2] at hl'
        obtain ⟨e, he, hid, hloc⟩ := findLoc_mem hl'
        have hid' : e.id = id := UScalar.eq_of_val_eq hid
        subst hid' hloc
        have hc := hlocs e he
        simp only [jumpLocOk, Bool.and_eq_true] at hc
        obtain ⟨hsrc, hc⟩ := hc
        split at hc
        · rename_i id' hid'
          split at hc
          · rename_i l hl
            simp only [decide_eq_true_eq] at hc
            refine ⟨l, srcOk_of fits.frame fits.save hsrc, hc, ?_⟩
            simp only [loc_cert]
            split at hid'
            · rename_i hnone
              cases hid'
              exact .inl ⟨indexOf_none hnone, hl⟩
            · rename_i j hj
              exact .inr ⟨j, id', indexOf_some hj, hid', hl⟩
          · cases hc
        · cases hc
      · exact args_typed_of hlen htyped
      · intro he
        simp only [decide_eq_true_eq] at he
        rcases hrank with hr | hr
        · exact absurd he hr
        · exact hr
    · cases hlocs
  · cases h

/-! ## `reds_check` and `cold_yield`: the pieces -/

theorem u64_toNat_ofNat (n : Nat) : (UInt64.ofNat n).toNat = n % 2 ^ 64 := by
  first
  | exact UInt64.toNat_ofNat
  | simp [UInt64.ofNat, UInt64.toNat]
  | rfl

/-- An immediate (`imm_stable`: low two bits `11`) represents the same value in every heap view. -/
theorem immStable_of {w : BitVec 64} (h3 : w.toNat % 4 = 3) : ImmStable w := by
  intro h h' v hr
  cases hr with
  | binary al lt _ =>
    exfalso
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h3; omega
  | subBinary al lt _ _ _ _ _ _ _ _ _ _ =>
    exfalso
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h3; omega
  | cons al lt =>
    exfalso
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h3; omega
  | tuple al lt =>
    exfalso
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h3; omega
  | closure al lt =>
    exfalso
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h3; omega
  | flatMap al lt =>
    exfalso
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h3; omega
  | hamtMap al lt =>
    exfalso
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h3; omega
  | exportFun al lt =>
    exfalso
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h3; omega
  | entity al lt =>
    exfalso
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h3; omega
  | port hn => exact .port hn
  | legacy hr hc =>
  obtain ⟨old, hrv, rfl⟩ := hr
  refine .legacy ⟨old, ?_, rfl⟩ hc
  have hw : (wordU w).toNat % 4 = 3 := by
    rw [wordU, u64_toNat_ofNat]; have := w.isLt; omega
  generalize wordU w = u at hrv hw
  cases hrv with
  | small hn => exact .small hn
  | atom ha => exact .atom ha
  | nil => exact .nil
  | pid hp => exact .pid hp
  | cons al lt _ _ _ _ =>
    rw [u64_toNat_ofNat] at hw; omega
  | tuple al lt _ _ _ =>
    rw [u64_toNat_ofNat] at hw; omega
  | float al lt _ _ =>
    rw [u64_toNat_ofNat] at hw; omega
  | bignum al lt _ _ _ _ _ =>
    rw [u64_toNat_ofNat] at hw; omega

/-- `call_safe` (`rs` the call's StackMap row). -/
def callSafeB (fx : Fx) (rs : List FLoc) (id : ssa.ValId) : Src → Bool
  | .imm w => !(fx.tyIs id .Term) || decide (w.toNat % 4 = 3)
  | .reg r => decide (r ∈ fx.arch.csrs) &&
      (if fx.tyIs id .Term then decide (FLoc.reg r ∈ rs) else decide (FLoc.reg r ∉ rs))
  | .slot o => decide (o.toNat % 8 = 0) &&
      (if fx.tyIs id .Term then decide (FLoc.slot o.toNat ∈ rs) else decide (FLoc.slot o.toNat ∉ rs))
  | _ => false

theorem callSafe_of {rs : List FLoc} {id : ssa.ValId} {c : Src} (h : callSafeB fx rs id c = true) :
    CallSafe fx.arch (toFuncCert fx.f modAtom base entry fx.rows).fn rs id c := by
  have ty : ∀ t, fx.tyIs id t = true ↔ SsaSym.TyIs (toFuncCert fx.f modAtom base entry fx.rows).fn id t := by
    intro t; simp [Fx.tyIs, toFuncCert, SsaSym.TyIs]
  cases c with
  | imm w =>
    simp only [callSafeB, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    intro ht
    rcases h with h | h
    · rw [(ty _).mpr ht] at h; cases h
    · exact immStable_of h
  | reg r =>
    simp only [callSafeB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hc, h⟩ := h
    refine ⟨hc, fun ht => ?_, fun ht => ?_⟩
    · rw [if_pos ((ty _).mpr ht)] at h; simpa using h
    · have : fx.tyIs id .Term = false := by
        cases e : fx.tyIs id .Term
        · rfl
        · exact absurd ((ty _).mp e) ht
      rw [if_neg (by rw [this]; simp)] at h; simpa using h
  | slot o =>
    simp only [callSafeB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hc, h⟩ := h
    refine ⟨hc, fun ht => ?_, fun ht => ?_⟩
    · rw [if_pos ((ty _).mpr ht)] at h; simpa using h
    · have : fx.tyIs id .Term = false := by
        cases e : fx.tyIs id .Term
        · rfl
        · exact absurd ((ty _).mp e) ht
      rw [if_neg (by rw [this]; simp)] at h; simpa using h
  | _ => cases h

/-- `roots_in_frame`. -/
def rootsInFrameB (fx : Fx) : Bool :=
  fx.safepoints.all fun rs => rs.all fun fl =>
    match fl with
    | .slot off => decide (off + 8 + fx.save ≤ fx.frame)
    | .reg _ => true

theorem rootsInFrame_of (fits : Fits fx prog g) (h : rootsInFrameB fx = true) :
    RootsInFrame fx.arch prog g := by
  intro p rs hrs fl hfl off hoff
  have mem := fits.rootsFrom p rs hrs
  simp only [rootsInFrameB, List.all_eq_true] at h
  have := h rs mem fl hfl
  subst hoff
  simp only [decide_eq_true_eq] at this
  rw [fits.save, fits.frame]; exact this

/-- `moves_locs i i2 from to avoid` (`avoid`: the register the row writes, if any). -/
def movesLocsB (fx : Fx) (i i2 a b : Nat) (avoid : Option Nat) : Bool :=
  match fx.row i2 with
  | some r2 => r2.loc.all fun e =>
      srcOkB fx.frame fx.save (Src.ofVLoc e.loc) &&
        (match Src.ofVLoc e.loc, avoid with
          | .reg r, some av => decide (r ≠ av)
          | _, _ => true) &&
        (match fx.loc i e.id with
          | some l => decide (fx.msrc a b (Src.ofVLoc e.loc) = Src.ofVLoc l)
          | none => false)
  | none => false

theorem movesLocs_of (fits : Fits fx prog g) {i a b : Nat} {avoid : Option Nat}
    (h : movesLocsB fx i (i + 1) a b avoid = true) :
    MovesLocs fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows) (base + i)
      (base + i + 1) (seg fx.ops a b) (fun r => avoid = some r) := by
  intro id l' hl'
  simp only [movesLocsB] at h
  split at h
  · rename_i r2 hr2
    simp only [List.all_eq_true] at h
    rw [show base + i + 1 = base + (i + 1) by omega, loc_cert] at hl'
    simp only [Fx.loc] at hl'
    rw [hr2] at hl'
    obtain ⟨e, he, hid, hloc⟩ := findLoc_mem hl'
    have hid' : e.id = id := UScalar.eq_of_val_eq hid
    subst hid' hloc
    have hc := h e he
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hsrc, hav⟩, hc⟩ := hc
    split at hc
    · rename_i l hl
      simp only [decide_eq_true_eq] at hc
      refine ⟨l, srcOk_of fits.frame fits.save hsrc, fun r hr hav' => ?_, hc, by rw [loc_cert]; exact hl⟩
      rw [hr] at hav
      subst hav'
      simp at hav
    · cases hc
  · cases h

theorem MovesLocs.mono {arch : Arch} {abi : Abi} {prog : Prog} {g : Nat} {fc : FuncCert} {pc pc' : Nat}
    {moves : List mach.MachOp} {P Q : Nat → Prop} (h : MovesLocs arch abi prog g fc pc pc' moves P)
    (hPQ : ∀ r, Q r → P r) : MovesLocs arch abi prog g fc pc pc' moves Q := by
  intro id l' hl'
  obtain ⟨l, h1, h2, h3, h4⟩ := h id l' hl'
  exact ⟨l, h1, fun r hr hq => h2 r hr (hPQ r hq), h3, h4⟩

theorem opt_inj {a b : Nat} (h : opt a = opt b) : a = b := by
  unfold opt at h
  split at h <;> split at h <;> simp_all

/-- Below `movesEnd` every op is a move; at it, none is. -/
theorem movesEnd_spec (ops : List mach.MachOp) (k : Nat) :
    (∀ j, k ≤ j → j < movesEnd ops k → ∃ op, ops[j]? = some op ∧ isMove op = true) ∧
    (∀ op, ops[movesEnd ops k]? = some op → isMove op = false) := by
  induction k using movesEnd.induct ops with
  | case1 k h hm ih =>
    rw [movesEnd, dif_pos h, if_pos hm]
    refine ⟨fun j hkj hj => ?_, ih.2⟩
    by_cases hjk : j = k
    · subst hjk; exact ⟨_, List.getElem?_eq_getElem h, hm⟩
    · exact ih.1 j (by omega) hj
  | case2 k h hm =>
    rw [movesEnd, dif_pos h, if_neg hm]
    refine ⟨fun j hkj hj => by omega, fun op hop => ?_⟩
    rw [List.getElem?_eq_getElem h] at hop
    cases hop
    simpa using hm
  | case3 k h =>
    rw [movesEnd, dif_neg h]
    refine ⟨fun j hkj hj => by omega, fun op hop => ?_⟩
    rw [List.getElem?_eq_none (by omega)] at hop
    cases hop

theorem isMove_of_moveOkB {arch : Arch} {frame save : Nat} {op : mach.MachOp}
    (h : moveOkB arch frame save op = true) : isMove op = true := by
  cases op <;> simp_all [moveOkB, isMove]

theorem isMove_of_xptrB {arch : Arch} {op : mach.MachOp} (h : (xptrB arch op).isSome = true) :
    isMove op = true := by
  cases op <;> simp_all [xptrB, isMove]

theorem isMove_of_xeB {arch : Arch} {op : mach.MachOp} {p : Nat} (h : xeB arch op = some p) :
    isMove op = true := by
  cases op <;> simp_all [xeB, isMove]

/-- A run of covered moves from `k` stops no later than `movesEnd`. -/
theorem movesOk_le_movesEnd {arch : Arch} {frame save : Nat} {ops : List mach.MachOp} {k b : Nat}
    (hkb : k ≤ b) (h : movesOkB arch frame save ops k b = true) : b ≤ movesEnd ops k := by
  have hle := le_movesEnd ops k
  apply Classical.byContradiction
  intro hlt
  simp only [movesOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  have hm := h.2 (movesEnd ops k - k) (by omega)
  rw [show k + (movesEnd ops k - k) = movesEnd ops k by omega] at hm
  unfold moveAtB at hm
  split at hm
  · rename_i op hop
    have := (movesEnd_spec ops k).2 op hop
    have mv : isMove op = true := by
      simp only [Bool.or_eq_true] at hm
      rcases hm with (hm | hm) | hm
      · exact isMove_of_moveOkB hm
      · exact isMove_of_xptrB hm
      · split at hm
        · rename_i p hp; exact isMove_of_xeB hp
        · cases hm
    rw [mv] at this
    cases this
  · cases hm

/-! ## `reds_check` and `cold_yield`: the checks -/

/-- `matches!(op(k), Some(Label(_)))`. -/
def isLabelAt (ops : List mach.MachOp) (k : Nat) : Bool :=
  match ops[k]? with
  | some (.Label _) => true
  | _ => false

theorem isLabelAt_spec {ops : List mach.MachOp} {k : Nat} (h : isLabelAt ops k = true) :
    ∃ l, ops[k]? = some (.Label l) := by
  unfold isLabelAt at h
  split at h
  · rename_i l hl; exact ⟨l, hl⟩
  · cases h

/-- `matches!(op(k), Some(CallRt { sym: Yield, .. }))`. -/
def isYieldAt (ops : List mach.MachOp) (k : Nat) : Bool :=
  match ops[k]? with
  | some (.CallRt .Yield _) => true
  | _ => false

theorem isYieldAt_spec {ops : List mach.MachOp} {k : Nat} (h : isYieldAt ops k = true) :
    ∃ sym, ops[k]? = some (.CallRt .Yield sym) := by
  unfold isYieldAt at h
  split at h
  · rename_i sym hs; exact ⟨sym, hs⟩
  · cases h

/-- `label_at_is(l, p)`. -/
def labelAtIs (labels : List Nat) (l p : Nat) : Bool :=
  decide (labelPos labels l = p ∧ p ≠ NONE)

/-- `op(k)` is `Jmp gl` with `label_at_is(gl, p)`. -/
def jmpToAt (ops : List mach.MachOp) (labels : List Nat) (k p : Nat) : Bool :=
  match ops[k]? with
  | some (.Jmp l) => labelAtIs labels l.val p
  | _ => false

theorem jmpToAt_spec {ops : List mach.MachOp} {labels : List Nat} (hl : LabelsOf ops labels)
    {k p : Nat} (h : jmpToAt ops labels k p = true) :
    ∃ gl, ops[k]? = some (.Jmp gl) ∧ LabelAt ops gl p := by
  unfold jmpToAt at h
  split at h
  · rename_i gl hg
    simp only [labelAtIs, decide_eq_true_eq] at h
    obtain ⟨l'', hv, hlab⟩ := hl.sound gl.val p h.1 h.2
    have : l'' = gl := UScalar.eq_of_val_eq hv
    subst this
    exact ⟨l'', hg, hlab⟩
  · cases h

/-- `reds_cold`'s loop body: one entry `e` of the next row's locations (`rs` the `Yield`'s StackMap
row; `[c1, c1e)` and `[c2, c2e)` the moves before and after the call). -/
def redsColdLoc (fx : Fx) (i k mend reds c1 c1e c2 c2e : Nat) (rs : List FLoc) (e : LocE) : Bool :=
  srcOkB fx.frame fx.save (Src.ofVLoc e.loc) &&
    callSafeB fx rs e.id (fx.msrc c2 c2e (Src.ofVLoc e.loc)) &&
    srcOkB fx.frame fx.save (fx.msrc c2 c2e (Src.ofVLoc e.loc)) &&
    srcOkB fx.frame fx.save (fx.msrc c1 c1e (fx.msrc c2 c2e (Src.ofVLoc e.loc))) &&
    (match fx.msrc c1 c1e (fx.msrc c2 c2e (Src.ofVLoc e.loc)) with
      | .reg r => decide (r ≠ reds)
      | _ => true) &&
    (match fx.loc i e.id with
      | some l => decide (fx.msrc k mend (fx.msrc c1 c1e (fx.msrc c2 c2e (Src.ofVLoc e.loc))) =
          Src.ofVLoc l)
      | none => false)

/-- `reds_cold` (`kc` the cold label's op, `p` the rejoin label's). -/
def redsCold (fx : Fx) (i k mend reds kc p : Nat) : Bool :=
  isLabelAt fx.ops kc &&
    fx.movesOk (kc + 1) (movesEnd fx.ops (kc + 1)) &&
    isYieldAt fx.ops (movesEnd fx.ops (kc + 1)) &&
    fx.movesOk (movesEnd fx.ops (kc + 1) + 1) (movesEnd fx.ops (movesEnd fx.ops (kc + 1) + 1)) &&
    jmpToAt fx.ops fx.labels (movesEnd fx.ops (movesEnd fx.ops (kc + 1) + 1)) p &&
    isLabelAt fx.ops p && decide (fx.opAtR (i + 1) = p + 1) &&
    fx.callCert (movesEnd fx.ops (kc + 1)) fx.rtAlign &&
    rootsInFrameB fx && fx.raFrame &&
    match fx.rootsAfter (movesEnd fx.ops (kc + 1) + 1), fx.row (i + 1) with
    | some rs, some r2 => r2.loc.all (redsColdLoc fx i k mend reds (kc + 1) (movesEnd fx.ops (kc + 1))
        (movesEnd fx.ops (kc + 1) + 1) (movesEnd fx.ops (movesEnd fx.ops (kc + 1) + 1)) rs)
    | _, _ => false

/-- `reds_row`. The rank check is `reds_row`'s first `if`, as an implication. -/
def redsRow (fx : Fx) (i : Nat) : Bool :=
  decide (fx.opAtR (i + 1) = fx.opAtR i → fx.rank (i + 1) < fx.rank i) &&
    match fx.ops[movesEnd fx.ops (fx.opAtR i)]?, fx.ops[movesEnd fx.ops (fx.opAtR i) + 1]? with
    | some (.AluRI .Sub reds _), some (.Jcc .Le l) =>
      decide (reds.val < 32) && !pinnedB fx.arch reds.val &&
        decide (labelPos fx.labels l.val ≠ NONE) &&
        isLabelAt fx.ops (movesEnd fx.ops (fx.opAtR i) + 2) &&
        decide (fx.opAtR (i + 1) = movesEnd fx.ops (fx.opAtR i) + 3) &&
        fx.movesOk (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) &&
        movesLocsB fx i (i + 1) (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) (some reds.val) &&
        redsCold fx i (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) reds.val (labelPos fx.labels l.val)
          (movesEnd fx.ops (fx.opAtR i) + 2)
    | _, _ =>
      decide (fx.opAtR (i + 1) ≠ NONE) && decide (fx.opAtR i ≤ fx.opAtR (i + 1)) &&
        fx.movesOk (fx.opAtR i) (fx.opAtR (i + 1)) &&
        movesLocsB fx i (i + 1) (fx.opAtR i) (fx.opAtR (i + 1)) none

theorem rtAlign_yield (fits : Fits fx prog g) :
    fx.arch.callAlign (.rt .Yield) = fx.rtAlign ∧ (fx.rtAlign = 8 ∨ fx.rtAlign = 16) := by
  rcases fits.real with h | h <;> simp [Fx.rtAlign, h, Arch.x86, Arch.a64]

theorem lt_of_getElem?_some {ops : List mach.MachOp} {k : Nat} {op : mach.MachOp}
    (h : ops[k]? = some op) : k < ops.length := by
  apply Classical.byContradiction
  intro hn
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

theorem redsColdOk_of {W : Type} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (fits : Fits fx prog g) {i k mend reds kc p : Nat}
    (h : redsCold fx i k mend reds kc p = true) :
    RedsColdOk fx.arch abiReal prog (abiTable (W := W) fx.arch thunkOf unpack exportOf) g
      (toFuncCert fx.f modAtom base entry fx.rows) (base + i) (seg fx.ops k mend) reds kc p := by
  simp only [redsCold, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlab, hm1⟩, hcall⟩, hm2⟩, hjmp⟩, hrej⟩, hnext⟩, hcc⟩, hroots⟩, hra⟩, h⟩ := h
  generalize hc1e : movesEnd fx.ops (kc + 1) = c1e at *
  generalize hc2e : movesEnd fx.ops (c1e + 1) = c2e at *
  have h1 : kc + 1 ≤ c1e := hc1e ▸ le_movesEnd _ _
  have h2 : c1e + 1 ≤ c2e := hc2e ▸ le_movesEnd _ _
  obtain ⟨hl1, mok1⟩ := movesOk_of fits.frame fits.save hm1
  obtain ⟨hl2, mok2⟩ := movesOk_of fits.frame fits.save hm2
  have len1 := seg_length h1 hl1
  have len2 := seg_length h2 hl2
  obtain ⟨sym, hsym⟩ := isYieldAt_spec hcall
  obtain ⟨gl, hgl, hglp⟩ := jmpToAt_spec fits.labels hjmp
  obtain ⟨back, hback⟩ := isLabelAt_spec hrej
  obtain ⟨al, al8⟩ := rtAlign_yield fits
  split at h
  · rename_i rs r2 hrs hr2
    simp only [List.all_eq_true] at h
    have e1 : kc + 1 + (seg fx.ops (kc + 1) c1e).length = c1e := by rw [len1]; omega
    have e2 : kc + 1 + (seg fx.ops (kc + 1) c1e).length + 1 + (seg fx.ops (c1e + 1) c2e).length = c2e := by
      rw [len1, len2]; omega
    refine ⟨⟨fx.ops, seg fx.ops (kc + 1) c1e, seg fx.ops (c1e + 1) c2e, sym, gl, back, rs, fits.hops,
      isLabelAt_spec hlab, seg_laid, mok1, by rw [e1]; exact hsym, by rw [e1]; exact fits.roots _ _ hrs,
      by rw [e1]; exact callCert_of fits al al8 hcc, ?_, mok2, by rw [e2]; exact hgl, hglp, hback, ?_,
      ?_⟩, rootsInFrame_of fits hroots, raFrame_of fits hra⟩
    · intro j hj
      rw [e1]
      exact seg_laid j hj
    · have hp := lt_of_getElem?_some hback
      have hs := fits.small
      rw [show base + i + 1 = base + (i + 1) by omega, ← hnext]
      exact opAt_cert (by rw [hnext]; unfold NONE at hs ⊢; omega)
    · intro id l' hl'
      rw [show base + i + 1 = base + (i + 1) by omega, loc_cert] at hl'
      simp only [Fx.loc] at hl'
      rw [hr2] at hl'
      obtain ⟨e, he, hid, hloc⟩ := findLoc_mem hl'
      have hid' : e.id = id := UScalar.eq_of_val_eq hid
      subst hid' hloc
      have hc := h e he
      simp only [redsColdLoc, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨hs1, hsafe⟩, hs2⟩, hs3⟩, hav⟩, hc⟩ := hc
      split at hc
      · rename_i l hl
        simp only [decide_eq_true_eq] at hc
        refine ⟨l, fx.msrc (c1e + 1) c2e (Src.ofVLoc e.loc), by rw [loc_cert]; exact hl,
          srcOk_of fits.frame fits.save hs1, rfl, callSafe_of hsafe, srcOk_of fits.frame fits.save hs2,
          srcOk_of fits.frame fits.save hs3, fun r hr => ?_, hc⟩
        simp only [Fx.msrc] at hav hr
        rw [hr] at hav
        simpa using hav
      · cases hc
  · simp at h

theorem redsRowOk_of {W : Type} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (fits : Fits fx prog g) {i : Nat} (hk : fx.opAtR i ≠ NONE) (h : redsRow fx i = true) :
    ∃ moves, RedsRowOk fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows) (base + i)
        fx.ops moves (fx.opAtR i) ∧
      (∀ (reds : Std.U8) (imm : Std.I32) (cold : Std.U32) (kc : Nat),
        fx.ops[fx.opAtR i + moves.length]? = some (.AluRI .Sub reds imm) →
        fx.ops[fx.opAtR i + moves.length + 1]? = some (.Jcc .Le cold) → LabelAt fx.ops cold kc →
        RedsColdOk fx.arch abiReal prog (abiTable (W := W) fx.arch thunkOf unpack exportOf) g
          (toFuncCert fx.f modAtom base entry fx.rows) (base + i) moves reds.val kc
          (fx.opAtR i + moves.length + 2)) ∧
      ((toFuncCert fx.f modAtom base entry fx.rows).opAt (base + i + 1) =
          (toFuncCert fx.f modAtom base entry fx.rows).opAt (base + i) → fx.rank (i + 1) < fx.rank i) := by
  simp only [redsRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hrank, h⟩ := h
  have rankOk : (toFuncCert fx.f modAtom base entry fx.rows).opAt (base + i + 1) =
      (toFuncCert fx.f modAtom base entry fx.rows).opAt (base + i) → fx.rank (i + 1) < fx.rank i := by
    rw [show base + i + 1 = base + (i + 1) by omega, opAt_cert', opAt_cert']
    intro he; exact hrank (opt_inj he)
  have start := opAt_cert (fx := fx) (modAtom := modAtom) (base := base) (entry := entry) hk
  generalize hkdef : fx.opAtR i = k at h hk start
  generalize hmend : movesEnd fx.ops k = mend at h
  have hkm : k ≤ mend := hmend ▸ le_movesEnd _ _
  split at h
  · rename_i reds imm l hA hJ
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hgpr, hpin⟩, hkc⟩, hback⟩, hnext⟩, hmo⟩, hml⟩, hcold⟩ := h
    obtain ⟨hl, mok⟩ := movesOk_of fits.frame fits.save hmo
    have len := seg_length hkm hl
    have hkl : k + (seg fx.ops k mend).length = mend := by rw [len]; omega
    obtain ⟨back, hb⟩ := isLabelAt_spec hback
    obtain ⟨l'', hv, hlab⟩ := fits.labels.sound l.val _ rfl hkc
    have : l'' = l := UScalar.eq_of_val_eq hv
    subst this
    refine ⟨seg fx.ops k mend, ⟨fits.hops, start, seg_laid, mok, .inr ⟨reds, imm, l'', back,
      labelPos fx.labels l''.val, hgpr, not_pinned hpin, by rw [hkl]; exact hA, by rw [hkl]; exact hJ,
      hlab, by rw [hkl]; exact hb, ?_, ?_⟩⟩, ?_, rankOk⟩
    · have hp := lt_of_getElem?_some hb
      have hs := fits.small
      rw [hkl, show base + i + 1 = base + (i + 1) by omega, ← hnext]
      exact opAt_cert (by rw [hnext]; unfold NONE at hs ⊢; omega)
    · exact MovesLocs.mono (movesLocs_of fits hml) (fun r hr => by rw [hr])
    · intro reds' imm' cold' kc' hA' hJ' hL'
      rw [hkl] at hA' hJ' ⊢
      have e1 := hA.symm.trans hA'
      have e2 := hJ.symm.trans hJ'
      simp only [Option.some.injEq, mach.MachOp.AluRI.injEq, mach.MachOp.Jcc.injEq, true_and] at e1 e2
      obtain ⟨rfl, rfl⟩ := e1
      subst e2
      rw [← fits.labels.complete l'' kc' hL']
      exact redsColdOk_of fits hcold
  · rename_i hnot
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hne, hkn⟩, hmo⟩, hml⟩ := h
    generalize hn : fx.opAtR (i + 1) = next at hne hkn hmo hml
    obtain ⟨hl, mok⟩ := movesOk_of fits.frame fits.save hmo
    have len := seg_length hkn hl
    have hkl : k + (seg fx.ops k next).length = next := by rw [len]; omega
    have hnm : next ≤ mend := hmend ▸ movesOk_le_movesEnd hkn hmo
    refine ⟨seg fx.ops k next, ⟨fits.hops, start, seg_laid, mok, .inl ⟨?_, ?_⟩⟩, ?_, rankOk⟩
    · rw [hkl, show base + i + 1 = base + (i + 1) by omega, ← hn]
      exact opAt_cert (by rw [hn]; exact hne)
    · exact MovesLocs.mono (movesLocs_of fits hml) (fun r hr => hr.elim)
    · intro reds imm cold kc hA hJ _
      rw [hkl] at hA hJ
      exfalso
      rcases Nat.lt_or_ge next mend with hlt | hge
      · obtain ⟨op, hop, hmv⟩ := (movesEnd_spec fx.ops k).1 next hkn (hmend ▸ hlt)
        rw [hA] at hop
        cases hop
        simp [isMove] at hmv
      · have : next = mend := by omega
        subst this
        exact hnot reds imm cold hA hJ

/-! ## `tail_mfa` -/

/-- `f0_builtin(&atoms[m], &atoms[f], n)` with the atom-table bounds checks. -/
def isF0Builtin (atoms : List String) (m f n : Nat) : Bool :=
  match atoms[m]?, atoms[f]? with
  | some sm, some sf => decide ((sm, sf, n) ∈ f0Builtins)
  | _, _ => false

/-- `packed_mfa(m, f, n)`: `encode_atom` of a `u32` atom always carries `TAG_ATOM`, so the tag
checks pass and `mid = m`, `fid = f`. -/
def packedMfa (m f n : Nat) : Option Nat :=
  if m ≤ 0xFFFF ∧ f ≤ 0xFFFF ∧ n ≤ 0xFFFF then some (m + f * 65536 + n * 4294967296) else none

/-- `NativeThunk::ApplyMfaPacked.func_id()`. -/
def applyMfaPackedId : Nat := 4294967292

/-- `NativeThunk::CallBifDirect.func_id()`. -/
def bifDirectId : Nat := 4294967291

/-- What the `tail_mfa` / `tail_bif_direct` checks read of the whole program, in the Lean program
and ABI table: the atom table, the `ApplyMfaPacked` and `CallBifDirect` thunk ids, the unpacking
of a packed MFA, and the direct-BIF keys as beamrt reads them (INST-BIFKEY: `directBifKeyOf` of
the same atom table). -/
structure ProgFits (atomsL : List String) (prog : Prog) (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat)) : Prop where
  atoms : ∀ i s, atomsL[i]? = some s → prog.atomName i = s
  mfaThunk : thunkOf applyMfaPackedId = some .applyMfaPacked
  unpack : ∀ m f n p, packedMfa m f n = some p → unpack (BitVec.ofNat 64 p) = some (m, f, n)
  bifThunk : thunkOf bifDirectId = some .bifDirect
  bifOfKey : ∀ key, prog.bifOfKey key = BeamcProofs.Top.directBifKeyOf atomsL key

/-- The linear checker's MFA unpacking (`matcher::packed_mfa` read back): module, function and
arity in the low three 16-bit fields. -/
def unpackLinear (w : BitVec 64) : Option (Nat × Nat × Nat) :=
  some (w.toNat % 65536, w.toNat / 65536 % 65536, w.toNat / 4294967296 % 65536)

/-- The linear checker's thunk table: `ApplyMfaPacked` and `CallBifDirect`. -/
def thunkOfLinear (n : Nat) : Option ThunkKind :=
  if n = applyMfaPackedId then some .applyMfaPacked
  else if n = bifDirectId then some .bifDirect else none

theorem unpackLinear_packed {m f n p : Nat} (h : packedMfa m f n = some p) :
    unpackLinear (BitVec.ofNat 64 p) = some (m, f, n) := by
  unfold packedMfa at h
  split at h
  · rename_i hb
    cases h
    have hlt : m + f * 65536 + n * 4294967296 < 2 ^ 64 := by omega
    simp only [unpackLinear, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Option.some.injEq,
      Prod.mk.injEq]
    omega
  · cases h

/-- **`ProgFits` with the linear tables** needs only the atom table and the program's direct-BIF
keys. -/
theorem progFits_linear {atoms : List String}
    (hatoms : ∀ i s, atoms[i]? = some s → prog.atomName i = s)
    (hkeys : ∀ key, prog.bifOfKey key = BeamcProofs.Top.directBifKeyOf atoms key) :
    ProgFits atoms prog thunkOfLinear unpackLinear :=
  ⟨hatoms, by simp [thunkOfLinear], fun _ _ _ _ h => unpackLinear_packed h,
    by simp [thunkOfLinear, applyMfaPackedId, bifDirectId], hkeys⟩

theorem isF0Builtin_of {atoms : List String} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} (pf : ProgFits atoms prog thunkOf unpack)
    {m f n : Nat} (h : isF0Builtin atoms m f n = true) :
    F0Builtin (prog.atomName m) (prog.atomName f) n := by
  unfold isF0Builtin at h
  split at h
  · rename_i sm sf hm hf
    simp only [decide_eq_true_eq] at h
    rw [pf.atoms _ _ hm, pf.atoms _ _ hf]
    exact h
  · cases h

/-- `x_src j`: x register `j`, `ctx.x[j]` below `CTX_X_REG_COUNT` (16), else the `x_extra` word
`j - 16` below `CTX_X_MAX_ARGS` (256). -/
def xSrcM (j : Nat) : Src :=
  if j < 16 then .ctxw (BitVec.ofNat 64 (0x68 + 8 * j))
  else if j < 256 then .xw (BitVec.ofNat 64 (8 * (j - 16)))
  else .none

/-- `arg_src a j`: argument `j` of a boxed call, an argument register, then x register
`j - |cArgs|`. -/
def argSrcM (arch : Arch) (j : Nat) : Src :=
  match arch.cArgs[j]? with
  | some r => .reg r
  | none => xSrcM (j - arch.cArgs.length)

/-- An argument location the checker names is the semantic one (`argSrc` over `abiReal`), inside
`|cArgs| + xMax`. -/
theorem argSrcM_eq {arch : Arch} {j : Nat} (h : argSrcM arch j ≠ .none) :
    argSrcM arch j = argSrc arch abiReal j ∧ j < arch.cArgs.length + abiReal.xMax := by
  unfold argSrcM argSrc xSrcM at *
  cases hr : arch.cArgs[j]? with
  | some r =>
    have := (List.getElem?_eq_some_iff.mp hr).1
    simp only [hr] at h ⊢
    refine ⟨?_, ?_⟩ <;> first | rfl | trivial | omega | (simp [abiReal]; omega)
  | none =>
    simp only [hr] at h ⊢
    have hge : arch.cArgs.length ≤ j := by
      by_contra hc
      rw [List.getElem?_eq_getElem (by omega)] at hr; cases hr
    have x16 : abiReal.xRegs = 16 := rfl
    have x256 : abiReal.xMax = 256 := rfl
    by_cases h16 : j - arch.cArgs.length < 16
    · simp only [h16, if_true, x16] at h ⊢
      refine ⟨?_, ?_⟩ <;> first | rfl | trivial | omega
    · by_cases h256 : j - arch.cArgs.length < 256
      · simp only [h16, h256, if_true, if_false, x16] at h ⊢
        refine ⟨?_, ?_⟩ <;> first | rfl | trivial | omega
      · simp [h16, h256] at h

/-- `tail_mfa_row`'s argument loop body: argument `j` is a `Term` whose row location the moves
leave in x register `j` (`x_src j`). -/
def tailMfaArg (fx : Fx) (i k mend : Nat) (args : List ssa.ValId) (j : Nat) : Bool :=
  match args[j]? with
  | some a =>
    fx.tyIs a .Term &&
      match fx.loc i a with
      | some l => decide (fx.msrc k mend (xSrcM j) = Src.ofVLoc l)
      | none => false
  | none => false

/-- `tail_mfa_row`'s cold fragment at `kc` (the `Label`): moves leaving the non-value in the
return register, the frame exit, `Ret`. -/
def tailMfaCold (fx : Fx) (kc : Nat) : Bool :=
  fx.movesOk (kc + 1) (movesEnd fx.ops (kc + 1)) &&
    decide (fx.msrc (kc + 1) (movesEnd fx.ops (kc + 1)) (.reg fx.arch.retReg) = .imm theNonValue) &&
    match fx.exitOps (movesEnd fx.ops (kc + 1)) with
    | some kret => decide (fx.ops[kret]? = some .Ret)
    | none => false

/-- `matches!(op(k), Some(TailJmpInd { reg }) if reg == ret)`. -/
def isTailJmpRet (fx : Fx) (k : Nat) : Bool :=
  match fx.ops[k]? with
  | some (.TailJmpInd r) => decide (r.val = fx.arch.retReg)
  | _ => false

/-- `tail_mfa_row`. -/
def tailMfaRow (fx : Fx) (atoms : List String) (i m f : Nat) (args : List ssa.ValId) : Bool :=
  isF0Builtin atoms m f args.length &&
    match packedMfa m f args.length, fx.ops[movesEnd fx.ops (fx.opAtR i)]?,
      fx.ops[movesEnd fx.ops (fx.opAtR i) + 1]?, fx.ops[movesEnd fx.ops (fx.opAtR i) + 2]?,
      fx.exitOps (movesEnd fx.ops (fx.opAtR i) + 3), fx.arch.cArgs[1]? with
    | some p, some (.CallFunc th _), some (.CmpRI a imm), some (.Jcc .Eq cl), some kt, some a1 =>
      decide (th.val = applyMfaPackedId) && decide (a.val = fx.arch.retReg) && decide (imm.bv = 0) &&
        decide (labelPos fx.labels cl.val ≠ NONE) && isTailJmpRet fx kt &&
        decide (fx.msrc (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) (.reg a1) =
          .imm (BitVec.ofNat 64 p)) &&
        decide (args.length ≤ 16) &&
        (List.range args.length).all
          (tailMfaArg fx i (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) args) &&
        tailMfaCold fx (labelPos fx.labels cl.val) &&
        fx.movesOk (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) &&
        fx.callCert (movesEnd fx.ops (fx.opAtR i)) 16 && rootsInFrameB fx && fx.raFrame
    | _, _, _, _, _, _ => false

theorem tailMfaCold_of (fits : Fits fx prog g) {kc : Nat} (h : tailMfaCold fx kc = true) :
    ∃ (cm : List mach.MachOp) (kRet : Nat),
      (∀ i (h : i < cm.length), fx.ops[kc + 1 + i]? = some cm[i]) ∧
      (MovesOk fx.arch abiReal prog g cm) ∧
      movesSrc fx.arch cm (.reg fx.arch.retReg) = .imm theNonValue ∧
      ExitOps prog g fx.ops (kc + 1 + cm.length) kRet ∧ fx.ops[kRet]? = some .Ret := by
  simp only [tailMfaCold, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hmo, hsrc⟩, h⟩ := h
  obtain ⟨hl, mok⟩ := movesOk_of fits.frame fits.save hmo
  have len := seg_length (le_movesEnd fx.ops (kc + 1)) hl
  split at h
  · rename_i kret hx
    simp only [decide_eq_true_eq] at h
    refine ⟨seg fx.ops (kc + 1) (movesEnd fx.ops (kc + 1)), kret, seg_laid, mok, hsrc, ?_, h⟩
    rw [len, show kc + 1 + (movesEnd fx.ops (kc + 1) - (kc + 1)) = movesEnd fx.ops (kc + 1) by
      have := le_movesEnd fx.ops (kc + 1); omega]
    exact exitOps_of fits.frame hx
  · cases h

theorem retReg_gpr (fits : Fits fx prog g) : fx.arch.retReg < 32 := by
  rcases fits.real with h | h <;> simp [h, Arch.x86, Arch.a64]

theorem align_mfa (fits : Fits fx prog g) :
    fx.arch.callAlign (.thunk .applyMfaPacked) = 16 := by
  rcases fits.real with h | h <;> simp [h, Arch.x86, Arch.a64]

theorem tailMfaRowOk_of {W : Type} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {atoms : List String} (fits : Fits fx prog g) (pf : ProgFits atoms prog thunkOf unpack)
    {i m f : Nat} {args : List ssa.ValId} (hk : fx.opAtR i ≠ NONE)
    (h : tailMfaRow fx atoms i m f args = true) :
    TailMfaRowOk fx.arch abiReal prog (abiTable (W := W) fx.arch thunkOf unpack exportOf) g
        (toFuncCert fx.f modAtom base entry fx.rows) (base + i) m f args unpack ∧
      F0Builtin (prog.atomName m) (prog.atomName f) args.length := by
  simp only [tailMfaRow, Bool.and_eq_true] at h
  obtain ⟨hb, h⟩ := h
  refine ⟨?_, isF0Builtin_of pf hb⟩
  have start := opAt_cert (fx := fx) (modAtom := modAtom) (base := base) (entry := entry) hk
  generalize hkdef : fx.opAtR i = k at h hk start
  generalize hmend : movesEnd fx.ops k = mend at h
  have hkm : k ≤ mend := hmend ▸ le_movesEnd _ _
  split at h
  · rename_i p th sym a imm cl kt a1 hp hcall hcmp hjcc hx ha1
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hth, ha⟩, himm⟩, hcl⟩, htj⟩, hpk⟩, hlen⟩, hargs⟩, hcold⟩, hmo⟩, hcc⟩,
      hroots⟩, hra⟩ := h
    obtain ⟨hl, mok⟩ := movesOk_of fits.frame fits.save hmo
    have len := seg_length hkm hl
    have hkl : k + (seg fx.ops k mend).length = mend := by rw [len]; omega
    obtain ⟨l', hv, hlab⟩ := fits.labels.sound cl.val _ rfl hcl
    have : l' = cl := UScalar.eq_of_val_eq hv
    subst this
    obtain ⟨cm, kRet, claid, cmok, csrc, cexit, cret⟩ := tailMfaCold_of fits hcold
    have htj' : fx.ops[kt]? = some (.TailJmpInd a) := by
      unfold isTailJmpRet at htj
      split at htj
      · rename_i r hr
        simp only [decide_eq_true_eq] at htj
        have : r = a := UScalar.eq_of_val_eq (htj.trans ha.symm)
        rw [hr, this]
      · cases htj
    refine ⟨⟨fx.ops, k, seg fx.ops k mend, th, sym, a, imm, l', labelPos fx.labels l'.val, kt, a1,
      BitVec.ofNat 64 p, cm, kRet, fits.hops, start, seg_laid, mok, by rw [hkl]; exact hcall,
      by rw [hth]; exact pf.mfaThunk, by rw [hkl]; exact hcmp, by rw [himm]; rfl,
      by show a.val < 32; rw [ha]; exact retReg_gpr fits, ha, by rw [hkl]; exact hjcc, hlab,
      by rw [hkl]; exact exitOps_of fits.frame hx, htj', ha1, hpk, pf.unpack _ _ _ _ hp, ?_, claid,
      cmok, csrc, cexit, cret, ?_⟩, rootsInFrame_of fits hroots, raFrame_of fits hra,
      by decide⟩
    · intro j a' hj
      have hjl : j < args.length := by
        apply Classical.byContradiction; intro hn
        rw [List.getElem?_eq_none (by omega)] at hj; cases hj
      have hc := hargs j hjl
      simp only [tailMfaArg, hj, Bool.and_eq_true] at hc
      obtain ⟨hty, hc⟩ := hc
      split at hc
      · rename_i l hl'
        simp only [decide_eq_true_eq] at hc
        have hj16 : j < 16 := by omega
        rw [show xSrcM j = .ctxw (BitVec.ofNat 64 (0x68 + 8 * j)) by simp [xSrcM, hj16]] at hc
        refine ⟨by simp [abiReal]; omega, tyIs_of hty, l, by rw [loc_cert]; exact hl', ?_⟩
        simpa [abiReal, Fx.msrc] using hc
      · cases hc
    · rw [hkl]
      exact callCert_of fits (align_mfa fits) (.inr rfl) hcc
  · cases h

/-! ## `tail_bif_direct` -/

/-- `first_of_name(atoms, f)`: `atoms[f]` exists and no earlier atom has its name. -/
def firstOfName (atoms : List String) (f : Nat) : Bool :=
  decide (f < atoms.length) && (List.range f).all (fun j => decide (atoms[j]? ≠ atoms[f]?))

/-- `direct_key_names(atoms, m, f, n, w)`: the key `w` is a `u32` whose low `MODULE_BITS` are `m`
and whose registry row (`directBifMfas`, `direct_bif::MFAS`) names `atoms[m]:atoms[f]/n`. -/
def directKeyNames (atoms : List String) (m f n : Nat) (w : BitVec 64) : Bool :=
  decide (w.toNat < 2 ^ 32) && decide (w.toNat % 2 ^ BeamcProofs.Top.directBifModuleBits = m) &&
    match BeamcProofs.Top.directBifMfas[w.toNat / 2 ^ BeamcProofs.Top.directBifModuleBits]? with
    | some (sm, sf, a) => decide (a = n) && decide (atoms[m]? = some sm) && decide (atoms[f]? = some sf)
    | none => false

/-- `tail_bif_direct_row`'s argument loop body: argument `j` is a `Term` whose row location the
moves leave in `A(2 + j)`. -/
def tailBifArg (fx : Fx) (i k mend : Nat) (args : List ssa.ValId) (j : Nat) : Bool :=
  match args[j]?, fx.arch.cArgs[2 + j]? with
  | some a, some r =>
    fx.tyIs a .Term &&
      match fx.loc i a with
      | some l => decide (fx.msrc k mend (.reg r) = Src.ofVLoc l)
      | none => false
  | _, _ => false

/-- `tail_bif_direct_row`. -/
def tailBifDirectRow (fx : Fx) (atoms : List String) (i m f : Nat) (args : List ssa.ValId) : Bool :=
  isF0Builtin atoms m f args.length && firstOfName atoms f &&
    decide (2 + args.length ≤ fx.arch.cArgs.length) &&
    match fx.ops[movesEnd fx.ops (fx.opAtR i)]?, fx.exitOps (movesEnd fx.ops (fx.opAtR i) + 1),
      fx.arch.cArgs[1]? with
    | some (.CallFunc th _), some kret, some a1 =>
      decide (th.val = bifDirectId) && decide (fx.ops[kret]? = some .Ret) &&
        (match fx.msrc (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) (.reg a1) with
          | .imm w => directKeyNames atoms m f args.length w
          | _ => false) &&
        (List.range args.length).all
          (tailBifArg fx i (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) args) &&
        fx.movesOk (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) &&
        fx.callCert (movesEnd fx.ops (fx.opAtR i)) 16 && rootsInFrameB fx && fx.raFrame
    | _, _, _ => false

/-- `matches!(op(mend), Some(CallFunc { func, .. }) if func == CallBifDirect)`. -/
def isBifDirectCall (fx : Fx) (k : Nat) : Bool :=
  match fx.ops[k]? with
  | some (.CallFunc th _) => decide (th.val = bifDirectId)
  | _ => false

/-- `tail_bif_row`: `tail_bif_direct` when the call after the moves is `CallBifDirect`, else
`tail_mfa`. -/
def tailBifRow (fx : Fx) (atoms : List String) (i m f : Nat) (args : List ssa.ValId) : Bool :=
  if isBifDirectCall fx (movesEnd fx.ops (fx.opAtR i)) then tailBifDirectRow fx atoms i m f args
  else tailMfaRow fx atoms i m f args

theorem firstOfName_idxOf {atoms : List String} {f : Nat} (h : firstOfName atoms f = true) :
    ∃ s, atoms[f]? = some s ∧ atoms.idxOf? s = some f := by
  simp only [firstOfName, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at h
  obtain ⟨hf, hall⟩ := h
  refine ⟨atoms[f], List.getElem?_eq_getElem hf, ?_⟩
  rw [List.idxOf?_eq_some_iff]
  refine ⟨hf, rfl, fun j hj => ?_⟩
  have := hall j hj
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hf] at this
  intro e; exact this (by rw [e])

/-- **A direct key names its builtin**: a key `direct_key_names` accepts for
`atoms[m]:atoms[f]/n`, with `atoms[f]` the first atom of its name, is read back by beamrt
(`directBifKeyOf`) as `(m, f, n)`. -/
theorem directBifKeyOf_of_names {atoms : List String} {m f n : Nat} {w : BitVec 64}
    (hk : directKeyNames atoms m f n w = true) (hfirst : firstOfName atoms f = true) :
    BeamcProofs.Top.directBifKeyOf atoms w.toNat = some (m, f, n) := by
  unfold directKeyNames at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨-, hmod⟩, hk⟩ := hk
  split at hk
  · rename_i sm sf a he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨rfl, -⟩, hsf⟩ := hk
    obtain ⟨s', hs', hidx⟩ := firstOfName_idxOf hfirst
    have : s' = sf := Option.some.inj (hs'.symm.trans hsf)
    subst this
    unfold BeamcProofs.Top.directBifKeyOf
    rw [he, hmod]
    simp [hidx]
  · cases hk

/-- `NativeThunk::CallBifDirect`'s call alignment: a thunk call, 16 on both targets. -/
theorem align_bifDirect (fits : Fits fx prog g) :
    fx.arch.callAlign (.thunk .bifDirect) = 16 := by
  rcases fits.real with h | h <;> simp [h, Arch.x86, Arch.a64]

theorem tailBifDirectRowOk_of {W : Type} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {atoms : List String} (fits : Fits fx prog g) (pf : ProgFits atoms prog thunkOf unpack)
    {i m f : Nat} {args : List ssa.ValId} (hk : fx.opAtR i ≠ NONE)
    (h : tailBifDirectRow fx atoms i m f args = true) :
    TailBifDirectRowOk fx.arch abiReal prog (abiTable (W := W) fx.arch thunkOf unpack exportOf) g
        (toFuncCert fx.f modAtom base entry fx.rows) (base + i) m f args ∧
      F0Builtin (prog.atomName m) (prog.atomName f) args.length := by
  simp only [tailBifDirectRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb, hfirst⟩, hcargs⟩, h⟩ := h
  refine ⟨?_, isF0Builtin_of pf hb⟩
  have start := opAt_cert (fx := fx) (modAtom := modAtom) (base := base) (entry := entry) hk
  generalize hkdef : fx.opAtR i = k at h hk start
  generalize hmend : movesEnd fx.ops k = mend at h
  have hkm : k ≤ mend := hmend ▸ le_movesEnd _ _
  split at h
  · rename_i th sym kret a1 hcall hx ha1
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hth, hret⟩, hkeyb⟩, hargs⟩, hmo⟩, hcc⟩, hroots⟩, hra⟩ := h
    obtain ⟨hl, mok⟩ := movesOk_of fits.frame fits.save hmo
    have len := seg_length hkm hl
    have hkl : k + (seg fx.ops k mend).length = mend := by rw [len]; omega
    split at hkeyb
    · rename_i w hw
      refine ⟨⟨fx.ops, k, seg fx.ops k mend, th, sym, kret, a1, w, fits.hops,
        start, seg_laid, mok, by rw [hkl]; exact hcall, by rw [hth]; exact pf.bifThunk,
        by rw [hkl]; exact exitOps_of fits.frame hx, hret, hcargs, ha1,
        by simpa [Fx.msrc] using hw, ?_, ?_, ?_⟩,
        rootsInFrame_of fits hroots, raFrame_of fits hra⟩
      · rw [pf.bifOfKey]
        exact directBifKeyOf_of_names hkeyb hfirst
      · intro j a' hj
        have hjl : j < args.length := by
          apply Classical.byContradiction; intro hn
          rw [List.getElem?_eq_none (by omega)] at hj; cases hj
        have hc := hargs j hjl
        unfold tailBifArg at hc
        split at hc
        · rename_i a0 r ha hr
          have : a0 = a' := Option.some.inj (ha.symm.trans hj)
          subst this
          simp only [Bool.and_eq_true] at hc
          obtain ⟨hty, hc⟩ := hc
          split at hc
          · rename_i l hl'
            simp only [decide_eq_true_eq] at hc
            exact ⟨tyIs_of hty, r, l, hr, by rw [loc_cert]; exact hl', by simpa [Fx.msrc] using hc⟩
          · cases hc
        · cases hc
      · rw [hkl]
        exact callCert_of fits (align_bifDirect fits) (.inr rfl) hcc
    · cases hkeyb
  · cases h

/-! ## `tail_direct` -/

/-- `ty_of`. -/
def tyOf (f : ssa.SsaFunction) (id : ssa.ValId) : Option ssa.ValType := f.val_types.val[id.val]?

/-- `matcher::entry_charged`: the first instruction of the entry block is `RedsCheck` with a
positive cost. -/
def entryCharged (f : ssa.SsaFunction) : Bool :=
  match f.blocks.val[0]? with
  | some b =>
    match b.instrs.val[0]? with
    | some (ssa.SsaInstr.RedsCheck cost) => decide (0 < cost.val)
    | _ => false
  | none => false

def isBoxed : ssa.CallConv → Bool
  | .Boxed => true
  | _ => false

theorem isBoxed_spec {c : ssa.CallConv} (h : isBoxed c = true) : c = .Boxed := by
  cases c
  · rfl
  · cases h

/-- What the `tail_direct` check reads of the whole program: function ids are not thunk ids
(thunks are numbered down from `u32::MAX`, functions up from `FIRST_FUNC_ID`). -/
structure FuncsFit (fns : List ssa.SsaFunction) (thunkOf : Nat → Option ThunkKind) : Prop where
  notThunk : ∀ n, n < fns.length → thunkOf n = none

/-- `tail_direct_row`'s type loop body. -/
def tailDirectTyped (f cf : ssa.SsaFunction) (args params : List ssa.ValId) (j : Nat) : Bool :=
  match args[j]?, params[j]? with
  | some a, some q => (tyOf f a).isSome && decide (tyOf f a = tyOf cf q)
  | _, _ => false

/-- `tail_direct_row`'s argument loop body: argument `j`'s row location moved into argument
location `j` (`arg_src`). -/
def tailDirectArg (fx : Fx) (i k mend : Nat) (args : List ssa.ValId) (j : Nat) : Bool :=
  match args[j]? with
  | some a =>
    match fx.loc i a with
    | some l => decide (fx.msrc k mend (argSrcM fx.arch j) = Src.ofVLoc l)
    | none => false
  | none => false

/-- `matches!(op(k), Some(TailJmpFunc { func }) if func == callee)`. -/
def isTailJmpFunc (fx : Fx) (k callee : Nat) : Bool :=
  match fx.ops[k]? with
  | some (.TailJmpFunc fu) => decide (fu.val = callee)
  | _ => false

/-- `tail_direct_row` (`fns`: the program's SSA functions). -/
def tailDirectRow (fx : Fx) (fns : List ssa.SsaFunction) (i callee : Nat) (args : List ssa.ValId) :
    Bool :=
  match fns[callee]? with
  | some cf =>
    match cf.blocks.val[0]? with
    | some b0 =>
      decide ((cf.id : Std.U32).val = callee) && isBoxed cf.conv &&
        !(decide (callee = (fx.f.id : Std.U32).val) && entryCharged fx.f) &&
        decide (args.length = b0.params.val.length) && decide (args.length ≤ 256) &&
        (List.range args.length).all (tailDirectTyped fx.f cf args b0.params.val) &&
        (match fx.exitOps (movesEnd fx.ops (fx.opAtR i)) with
          | some kt => isTailJmpFunc fx kt callee
          | none => false) &&
        (List.range args.length).all
          (tailDirectArg fx i (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) args) &&
        fx.movesOk (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i))
    | none => false
  | none => false

/-- **`FuncsFit` with the linear thunk table**: fewer functions than the first thunk id. -/
theorem funcsFit_linear {fns : List ssa.SsaFunction} (h : fns.length ≤ bifDirectId) :
    FuncsFit fns thunkOfLinear :=
  ⟨fun n hn => by
    simp only [thunkOfLinear]
    rw [if_neg (by simp only [applyMfaPackedId, bifDirectId] at h ⊢; omega),
      if_neg (by simp only [bifDirectId] at h ⊢; omega)]⟩

theorem lt_of_get?_some {α} {l : List α} {j : Nat} {a : α} (h : l[j]? = some a) : j < l.length := by
  apply Classical.byContradiction
  intro hn
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

theorem tailDirectRowOk_of {W : Type} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {fns : List ssa.SsaFunction} (fits : Fits fx prog g) (ff : FuncsFit fns thunkOf)
    {i callee : Nat} {args : List ssa.ValId} {fc' : FuncCert} (hk : fx.opAtR i ≠ NONE)
    (hfn : fns[callee]? = some fc'.fn)
    (hentry : (fc'.fn.blocks.val[0]?).map (fun b => b.params.val) = some fc'.entry)
    (h : tailDirectRow fx fns i callee args = true) :
    TailDirectRowOk fx.arch abiReal prog (abiTable (W := W) fx.arch thunkOf unpack exportOf) g
        (toFuncCert fx.f modAtom base entry fx.rows) (base + i) callee fc' args ∧
      fc'.fn.conv = .Boxed := by
  have hlt : callee < fns.length := lt_of_get?_some hfn
  unfold tailDirectRow at h
  rw [hfn] at h
  simp only at h
  split at h
  · rename_i b0 hb0
    rw [hb0] at hentry
    simp only [Option.map_some, Option.some.injEq] at hentry
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hconv⟩, _⟩, hcount⟩, _⟩, htyped⟩, htail⟩, hargs⟩, hmo⟩ := h
    have start := opAt_cert (fx := fx) (modAtom := modAtom) (base := base) (entry := entry) hk
    generalize hkdef : fx.opAtR i = k at htail hargs hmo start
    generalize hmend : movesEnd fx.ops k = mend at htail hargs hmo
    have hkm : k ≤ mend := hmend ▸ le_movesEnd _ _
    obtain ⟨hl, mok⟩ := movesOk_of fits.frame fits.save hmo
    have len := seg_length hkm hl
    have hkl : k + (seg fx.ops k mend).length = mend := by rw [len]; omega
    split at htail
    · rename_i kt hx
      unfold isTailJmpFunc at htail
      split at htail
      · rename_i fu hfu
        simp only [decide_eq_true_eq] at htail
        refine ⟨⟨⟨fx.ops, k, seg fx.ops k mend, kt, fu, fits.hops, start, seg_laid, mok,
          by rw [hkl]; exact exitOps_of fits.frame hx, hfu, htail, ff.notThunk _ hlt, ?_⟩,
          by rw [← hentry]; exact hcount, ?_⟩, isBoxed_spec hconv⟩
        · intro j a hj
          have hc := hargs j (lt_of_get?_some hj)
          cases hl' : fx.loc i a with
          | none => simp [tailDirectArg, hj, hl'] at hc
          | some l =>
            simp only [tailDirectArg, hj, hl', decide_eq_true_eq] at hc
            have hne : argSrcM fx.arch j ≠ .none := by
              intro e
              rw [e, Fx.msrc, movesSrc_none] at hc
              exact ofVLoc_ne_none l hc.symm
            obtain ⟨ha, hjb⟩ := argSrcM_eq hne
            rw [ha] at hc
            exact ⟨l, hjb, by rw [loc_cert]; exact hl', hc⟩
        · intro j a q hj hq
          rw [← hentry] at hq
          have hc := htyped j (lt_of_get?_some hj)
          simp only [tailDirectTyped, hj, hq, Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨hs, he⟩ := hc
          obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hs
          refine ⟨ty, hty, ?_⟩
          show tyOf fc'.fn q = some ty
          rw [← he]; exact hty
      · cases htail
    · cases htail
  · cases h

/-! ## Entry -/

/-- `entry_loc_ok` (`p`: the op after the frame, `k0`: row 0's boundary). -/
def entryLocOk (fx : Fx) (params : List ssa.ValId) (p k0 : Nat) (e : LocE) : Bool :=
  match indexOf params e.id with
  | none => true
  | some j =>
    decide (argSrcM fx.arch j ≠ .none) && srcOkB fx.frame fx.save (Src.ofVLoc e.loc) &&
      decide (fx.msrc p k0 (Src.ofVLoc e.loc) = argSrcM fx.arch j)

/-- `entry_body`'s `from`. -/
def entryFrom (fx : Fx) (q : Nat) : Option Nat :=
  if fx.frame = 0 then some q
  else match fx.ops[q]? with
    | some (mach.MachOp.FrameEnter fr) => if fr.val = fx.frame then some (q + 1) else none
    | _ => none

/-- `entry_body`. -/
def entryBody (fx : Fx) (q : Nat) : Bool :=
  decide (fx.opAtR 0 ≠ NONE) &&
    match entryFrom fx q, fx.f.blocks.val[0]?, fx.row 0 with
    | some p, some b0, some r0 =>
      decide (p ≤ fx.opAtR 0) && fx.movesOk p (fx.opAtR 0) && nodupB b0.params.val &&
        r0.loc.all (entryLocOk fx b0.params.val p (fx.opAtR 0))
    | _, _, _ => false

/-- `probe_ok`. `nn = -(n as i64)`, read as the 64-bit negation of the sign extension. -/
def probeOk (fx : Fx) : Bool :=
  match fx.ops[0]?, fx.ops[1]?, fx.ops[2]?, fx.ops[3]?, fx.ops[4]? with
  | some (mach.MachOp.Lea s0 b0 n), some (mach.MachOp.Load s1 c off), some (mach.MachOp.CmpRR a b),
      some (mach.MachOp.Jcc .Ult cl), some (mach.MachOp.Label _) =>
    decide (b0.val = fx.arch.spReg) && decide (c.val = fx.arch.ctxReg) &&
      decide (off.bv = BitVec.ofNat 32 0x10) && decide (a = s0) && decide (b = s1) &&
      decide (labelPos fx.labels cl.val ≠ NONE) &&
      (match fx.ops[labelPos fx.labels cl.val + 1]? with
        | some (mach.MachOp.GrowStack gs) => decide (fx.frame ≤ gs.val)
        | _ => false) &&
      jmpToAt fx.ops fx.labels (labelPos fx.labels cl.val + 2) 4 &&
      decide (0 ≤ (-(n.bv.signExtend 64)).toInt) &&
      decide (fx.frame ≤ (-(n.bv.signExtend 64)).toNat) &&
      decide ((-(n.bv.signExtend 64)).toNat < 2 ^ 31) &&
      decide (s0.val < 32) && decide (s1.val < 32) && !pinnedB fx.arch s0.val &&
      !pinnedB fx.arch s1.val && !decide (s0.val ∈ fx.arch.cArgs) &&
      !decide (s1.val ∈ fx.arch.cArgs) && decide (s0 ≠ s1)
  | _, _, _, _, _ => false

/-- `cert::STACK_GUARD`: a frame of at most this many bytes needs no stack probe (the ABI's
`stackGuard`, `stackGuard_eq_abi`). -/
def stackGuard : Nat := 18544

theorem stackGuard_eq_abi : stackGuard = abiReal.stackGuard := rfl

/-- `entry_cert`. -/
def entryCert (fx : Fx) : Bool :=
  (decide (fx.frame ≤ stackGuard) && entryBody fx 0) || (probeOk fx && entryBody fx 5)

theorem nodup_idx {vs : List ssa.ValId} (hn : vs.Nodup) {i j : Nat} {a : ssa.ValId}
    (hi : vs[i]? = some a) (hj : vs[j]? = some a) : i = j := by
  have hi' := lt_of_get?_some hi
  have hj' := lt_of_get?_some hj
  rw [List.getElem?_eq_getElem hi', Option.some.injEq] at hi
  rw [List.getElem?_eq_getElem hj', Option.some.injEq] at hj
  have := (List.nodup_iff_injective_get.mp hn) (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩)
    (by simp only [List.get_eq_getElem]; rw [hi, hj])
  simpa using this

theorem entryBodyOk_of (fits : Fits fx prog g) {q : Nat}
    (hentry : (fx.f.blocks.val[0]?).map (fun b => b.params.val) = some entry)
    (h : entryBody fx q = true) :
    ∃ moves, EntryBodyOk fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows)
      fx.ops moves q := by
  simp only [entryBody, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hk, h⟩ := h
  have start := opAt_cert (fx := fx) (modAtom := modAtom) (base := base) (entry := entry) hk
  rw [Nat.add_zero] at start
  generalize hkdef : fx.opAtR 0 = k0 at h hk start
  split at h
  · rename_i p b0 r0 hp hb0 hr0
    rw [hb0] at hentry
    simp only [Option.map_some, Option.some.injEq] at hentry
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨hpk, hmo⟩, hnd⟩, hlocs⟩ := h
    obtain ⟨hl, mok⟩ := movesOk_of fits.frame fits.save hmo
    have len := seg_length hpk hl
    have hpl : p + (seg fx.ops p k0).length = k0 := by rw [len]; omega
    have hnodup := nodup_of hnd
    refine ⟨seg fx.ops p k0, fits.hops, ?_, mok, ?_⟩
    · unfold entryFrom at hp
      split at hp
      · rename_i h0
        cases hp
        exact .inl ⟨by rw [fits.frame]; exact h0, by rw [hpl]; exact start, seg_laid⟩
      · rename_i h0
        split at hp
        · rename_i fr hfr
          split at hp
          · rename_i hfv
            cases hp
            refine .inr ⟨by rw [fits.frame]; exact h0, ⟨fr, by rw [fits.frame]; exact hfv, hfr⟩,
              by rw [hpl]; exact start, fun i hi => ?_⟩
            have := seg_laid (ops := fx.ops) (a := q + 1) (b := k0) i hi
            rwa [show q + 1 + i = q + 1 + i from rfl] at this
          · cases hp
        · cases hp
    · intro j id l hj hl'
      have hl0 : fx.loc 0 id = some l := by
        have := hl'
        rw [show (toFuncCert fx.f modAtom base entry fx.rows).base = base + 0 from rfl,
          loc_cert] at this
        exact this
      simp only [Fx.loc, hr0] at hl0
      obtain ⟨e, he, hid, hloc⟩ := findLoc_mem hl0
      have hid' : e.id = id := UScalar.eq_of_val_eq hid
      subst hid' hloc
      have hc := hlocs e he
      have hj' : b0.params.val[j]? = some e.id := by
        rw [hentry]; exact hj
      unfold entryLocOk at hc
      split at hc
      · rename_i hn
        exact absurd (List.mem_of_getElem? hj') (indexOf_none hn)
      · rename_i j' hj''
        have hjj := nodup_idx hnodup (indexOf_some hj'') hj'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [hjj] at hc
        obtain ⟨ha, hjb⟩ := argSrcM_eq hc.1.1
        rw [ha] at hc
        exact ⟨hjb, srcOk_of fits.frame fits.save hc.1.2, hc.2⟩
  · cases h

theorem probeOk_of {W : Type} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (fits : Fits fx prog g) (h : probeOk fx = true) :
    ProbeOk fx.arch abiReal prog (abiTable (W := W) fx.arch thunkOf unpack exportOf) g fx.ops := by
  unfold probeOk at h
  split at h
  · rename_i s0 b0 n s1 c off a b cl back h0 h1 h2 h3 h4
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp, hctx⟩, hoff⟩, rfl⟩, rfl⟩, hcl⟩, hgrow⟩, hjmp⟩, hn0⟩, hfr⟩, hn31⟩,
      hg0⟩, hg1⟩, hp0⟩, hp1⟩, ha0⟩, ha1⟩, hne⟩ := h
    obtain ⟨l', hv, hlab⟩ := fits.labels.sound cl.val _ rfl hcl
    have : l' = cl := UScalar.eq_of_val_eq hv
    subst this
    obtain ⟨gl, hgl, hglab⟩ := jmpToAt_spec fits.labels hjmp
    split at hgrow
    · rename_i gs hgs
      simp only [decide_eq_true_eq] at hgrow
      have regs := fits.real
      refine ⟨⟨a, b, b0, c, n, off, (-(n.bv.signExtend 64)).toNat, l', back, gl,
        labelPos fx.labels l'.val, gs, hsp, hctx, ?_, ?_, h0, h1, h2, h3, h4, hlab, hgs, hgl, hglab,
        ?_, by rw [fits.frame]; exact hfr, hn31, ?_, by rw [fits.frame]; exact hgrow, hg0, hg1,
        not_pinned hp0, not_pinned hp1, ha0, ha1, fun e => hne (UScalar.eq_of_val_eq e)⟩⟩
      · show b0.val < 32
        rw [hsp]; rcases regs with r | r <;> simp [r, Arch.x86, Arch.a64]
      · show c.val < 32
        rw [hctx]; rcases regs with r | r <;> simp [r, Arch.x86, Arch.a64]
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.neg_neg]
      · rw [hoff]; simp [abiReal]
    · cases hgrow
  · cases h

theorem entryCert_of {W : Type} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (fits : Fits fx prog g)
    (hentry : (fx.f.blocks.val[0]?).map (fun b => b.params.val) = some entry)
    (h : entryCert fx = true) :
    EntryCert fx.arch abiReal prog (abiTable (W := W) fx.arch thunkOf unpack exportOf) g
      (toFuncCert fx.f modAtom base entry fx.rows) := by
  simp only [entryCert, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hg, hb⟩ | ⟨hp, hb⟩
  · obtain ⟨moves, ok⟩ := entryBodyOk_of (modAtom := modAtom) (base := base) fits hentry hb
    exact ⟨fx.ops, moves, fits.hops, .inl ⟨by rw [fits.frame]; exact hg, ok⟩⟩
  · obtain ⟨moves, ok⟩ := entryBodyOk_of (modAtom := modAtom) (base := base) fits hentry hb
    exact ⟨fx.ops, moves, fits.hops, .inr ⟨probeOk_of fits hp, ok⟩⟩

/-! ## The driver: `check_row`, `check_block`, `check_func_cert` -/

/-- `loc_ok` (the slot sum guarded as in `slot_in`). -/
def locOkB (fx : Fx) : VLoc → Bool
  | .at (.slot off) => decide (off % 8 = 0) && slotInB fx.frame fx.save off
  | .at (.reg r) => !pinnedB fx.arch r
  | .imm _ => true

theorem locOk_of (fits : Fits fx prog g) {l : VLoc} (h : locOkB fx l = true) :
    LocOk fx.arch prog g l := by
  rcases l with (r | off) | w
  · simp only [locOkB, pinnedB, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · simp only [locOkB, slotInB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h8, hf, -, hs⟩ := h
    refine ⟨h8, ?_, ?_⟩
    · rw [fits.save, fits.frame]; exact hs
    · rw [fits.frame]; exact hf
  · trivial

/-- `check_row`'s location loop body: entry `j` a good location, the ids ascending. -/
def rowLocOk (fx : Fx) (ls : List LocE) (j : Nat) : Bool :=
  match ls[j]? with
  | some e =>
    locOkB fx e.loc &&
      (match j with
        | 0 => true
        | j' + 1 =>
          match ls[j']? with
          | some e0 => decide (e0.id.val < e.id.val)
          | none => false)
  | none => false

/-- `check_row`'s row shape: a boundary within the ops, no return point, nothing across, good
locations. -/
def rowShape (fx : Fx) (r : RowC) : Bool :=
  decide (r.opAt ≠ NONE) && decide (r.opAt < fx.ops.length) && decide (r.retOpAt = NONE) &&
    r.locAcross.isEmpty && (List.range r.loc.length).all (rowLocOk fx r.loc)

/-- The destination `check_row`'s flow check exempts: a constant's, a literal's. -/
def rowDst : ssa.SsaInstr → Option ssa.ValId
  | .ConstLiteral d _ => some d
  | .ConsHead d _ => some d
  | .ConsTail d _ => some d
  | ins => constDst ins

/-- `flowInstr`'s loop (`r2` the next row). -/
def flowInstrOk (fx : Fx) (i : Nat) (ins : ssa.SsaInstr) (r2 : RowC) : Bool :=
  r2.loc.all (fun e =>
    (match rowDst ins with
      | some d => decide (d.val = e.id.val)
      | none => false) || (fx.loc i e.id).isSome)

/-- `flowEdge`'s loop (`tr` the target's first row). -/
def flowEdgeOk (fx : Fx) (i : Nat) (params : List ssa.ValId) (tr : RowC) : Bool :=
  tr.loc.all (fun e => params.any (fun q => decide (q.val = e.id.val)) || (fx.loc i e.id).isSome)

theorem blockPc_add (f : ssa.SsaFunction) (base b : Nat) : blockPc f base b = base + blockPc f 0 b := by
  unfold blockPc
  generalize f.blocks.val.take b = l
  suffices h : ∀ acc, l.foldl (fun pc b => pc + b.instrs.val.length + 1) (base + acc) =
      base + l.foldl (fun pc b => pc + b.instrs.val.length + 1) acc by simpa using h 0
  induction l with
  | nil => intro acc; rfl
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [show base + acc + x.instrs.val.length + 1 = base + (acc + x.instrs.val.length + 1) by omega]
    exact ih _

/-! ## `switch` -/

/-- `switch_key_word`. -/
def switchWord : ssa.SwitchKey → Option (BitVec 64)
  | .Small n =>
    if fixMin ≤ n.val ∧ n.val ≤ fixMax then some (BitVec.ofNat 64 (encodeSmall n.val).toNat) else none
  | .Atom a => some (BitVec.ofNat 64 (encodeAtom a.val).toNat)

theorem switchWord_of {k : ssa.SwitchKey} {w : BitVec 64} (h : switchWord k = some w) :
    KeyWord k w := by
  cases k with
  | Small n =>
    simp only [switchWord] at h
    split at h
    · rename_i hn; cases h; exact ⟨hn, rfl⟩
    · cases h
  | Atom a => cases h; rfl

/-- `switch_cmp`: where the chain continues when the words are equal, and when they differ. -/
def switchCmp (ops : List mach.MachOp) (labels : List Nat) (p key : Nat) (w : BitVec 64) :
    Option (Nat × Nat) :=
  match ops[p]? with
  | some (.CmpRI a imm) =>
    if a.val = key ∧ imm.bv.signExtend 64 = w then
      match ops[p + 1]? with
      | some (.Jcc c l) =>
        if labelPos labels l.val ≠ NONE then
          match ops[labelPos labels l.val]? with
          | some (.Label _) =>
            (match c with
              | .Eq => some (labelPos labels l.val + 1, p + 2)
              | .Ne => some (p + 2, labelPos labels l.val + 1)
              | _ => none)
          | _ => none
        else none
      | _ => none
    else none
  | _ => none

theorem cmpAt_of {ops : List mach.MachOp} {labels : List Nat} (hl : LabelsOf ops labels)
    {p key : Nat} (gpr : key < 32) {w : BitVec 64} {eq ne : Nat}
    (h : switchCmp ops labels p key w = some (eq, ne)) : CmpAt ops p key w eq ne := by
  unfold switchCmp at h
  split at h
  · rename_i a imm hcmp
    split at h
    · rename_i hw
      obtain ⟨rfl, himm⟩ := hw
      split at h
      · rename_i c l hjcc
        split at h
        · rename_i hq
          obtain ⟨l', hv, hl'⟩ := hl.sound l.val _ rfl hq
          obtain rfl : l' = l := UScalar.eq_of_val_eq hv
          split at h
          · split at h
            · cases h
              exact ⟨a, imm, .Eq, l', _, l', hcmp, rfl, gpr, himm, hjcc, hl', hl',
                .inl ⟨rfl, rfl, rfl⟩⟩
            · cases h
              exact ⟨a, imm, .Ne, l', _, l', hcmp, rfl, gpr, himm, hjcc, hl', hl',
                .inr ⟨rfl, rfl, rfl⟩⟩
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- `arm_loc_ok`: `jump_loc_ok` through the row's moves `[k, c)` and the edge's `[s, m)`. -/
def armLocOk (fx : Fx) (i k c s m : Nat) (params args : List ssa.ValId) (e : LocE) : Bool :=
  srcOkB fx.frame fx.save (Src.ofVLoc e.loc) &&
    srcOkB fx.frame fx.save (fx.msrc s m (Src.ofVLoc e.loc)) &&
    match (match indexOf params e.id with
        | none => some e.id
        | some j => args[j]?) with
    | some id => (match fx.loc i id with
        | some l => decide (fx.msrc k c (fx.msrc s m (Src.ofVLoc e.loc)) = Src.ofVLoc l)
        | none => false)
    | none => false

/-- `arm_row`'s moves' end: the target's boundary inside the maximal run, else the run's end. -/
def armM (fx : Fx) (s kt : Nat) : Nat :=
  if s ≤ kt ∧ kt ≤ movesEnd fx.ops s then kt else movesEnd fx.ops s

/-- `arm_row`: the ops from `s`, after the row's moves `[k, c)`, are the edge to `target`. -/
def armRow (fx : Fx) (i k c s : Nat) (target : ssa.BlockId) (args : List ssa.ValId) : Bool :=
  match fx.f.blocks.val[target.val]?, fx.blockRow[target.val]? with
  | some tblk, some tpc =>
    nodupB tblk.params.val && decide (tblk.params.val.length = args.length) &&
      (List.range args.length).all (fun j => match args[j]? with
        | some a => argTyped fx tblk.params.val j a
        | none => false) &&
      decide (fx.opAtR tpc ≠ NONE) &&
      (edgeOpsB fx.ops fx.labels (armM fx s (fx.opAtR tpc)) (fx.opAtR tpc)).isSome &&
      fx.movesOk s (armM fx s (fx.opAtR tpc)) &&
      (match fx.row tpc with
        | some r2 =>
          r2.loc.all (armLocOk fx i k c s (armM fx s (fx.opAtR tpc)) tblk.params.val args)
        | none => false)
  | _, _ => false

/-- `switch_row`'s chain from op `p`: the cases, then the default. -/
def chainRow (fx : Fx) (i k c key : Nat) (d : ssa.BlockId) (da : List ssa.ValId) :
    List ssa.SwitchCase → Nat → Bool
  | [], p => armRow fx i k c p d da
  | x :: xs, p =>
    match switchWord x.key with
    | some w =>
      (match switchCmp fx.ops fx.labels p key w with
        | some (eq, ne) =>
          armRow fx i k c eq x.target x.args.val && chainRow fx i k c key d da xs ne
        | none => false)
    | none => false

/-- `switch_row`. -/
def switchRow (fx : Fx) (i : Nat) (val : ssa.ValId) (kind : ssa.SwitchKind)
    (cases : List ssa.SwitchCase) (d : ssa.BlockId) (da : List ssa.ValId) : Bool :=
  (match kind with
    | .Exact => true
    | .TupleArity => false) && fx.tyIs val .Term && !cases.isEmpty &&
    match fx.ops[movesEnd fx.ops (fx.opAtR i)]? with
    | some (.CmpRI key _) =>
      (match fx.loc i val with
        | some l => decide (fx.msrc (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) (.reg key.val) =
            Src.ofVLoc l)
        | none => false) &&
        decide (key.val < 32) && fx.movesOk (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) &&
        chainRow fx i (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) key.val d da cases
          (movesEnd fx.ops (fx.opAtR i))
    | _ => false

theorem le_armM (fx : Fx) (s kt : Nat) : s ≤ armM fx s kt := by
  unfold armM
  split
  · rename_i h; exact h.1
  · exact le_movesEnd fx.ops s

theorem armOk_of (fits : Fits fx prog g) {i k c s : Nat} {target : ssa.BlockId}
    {args : List ssa.ValId} (h : armRow fx i k c s target args = true) :
    ArmOk fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows) (base + i) fx.ops
      (seg fx.ops k c) s target args := by
  unfold armRow at h
  split at h
  · rename_i tblk tpc htb htr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hnd, hlen⟩, htyped⟩, hkt⟩, hedge⟩, hmo⟩, hlocs⟩ := h
    simp only [List.all_eq_true, List.mem_range] at htyped
    generalize hm : armM fx s (fx.opAtR tpc) = m at hedge hmo hlocs
    have hsm : s ≤ m := hm ▸ le_armM fx s _
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hedge
    obtain ⟨hl, mok⟩ := movesOk_of fits.frame fits.save hmo
    have len := seg_length hsm hl
    have e0 : tpc = blockPc fx.f 0 target.val := by
      have := fits.blockRow _ (lt_of_get?_some htb)
      rw [htr] at this; exact Option.some.inj this
    have ebp : blockPc (toFuncCert fx.f modAtom base entry fx.rows).fn
        (toFuncCert fx.f modAtom base entry fx.rows).base target.val = base + tpc := by
      show blockPc fx.f base target.val = _
      rw [blockPc_add, e0]
    split at hlocs
    · rename_i r2 hr2
      simp only [List.all_eq_true] at hlocs
      refine ⟨tblk, seg fx.ops s m, fx.opAtR tpc, htb, nodup_of hnd,
        args_typed_of hlen htyped, seg_laid, mok,
        by rw [len, show s + (m - s) = m by omega]; exact (edgeOps_of fits.labels he).1,
        by rw [ebp]; exact opAt_cert hkt, ?_⟩
      intro id l' hl'
      rw [ebp, loc_cert] at hl'
      simp only [Fx.loc, hr2] at hl'
      obtain ⟨e, he, hid, hloc⟩ := findLoc_mem hl'
      have hid' : e.id = id := UScalar.eq_of_val_eq hid
      subst hid' hloc
      have hc := hlocs e he
      simp only [armLocOk, Bool.and_eq_true] at hc
      obtain ⟨⟨hsrc, hsrc'⟩, hc⟩ := hc
      split at hc
      · rename_i id' hid'
        split at hc
        · rename_i l hl
          simp only [decide_eq_true_eq] at hc
          refine ⟨l, srcOk_of fits.frame fits.save hsrc, srcOk_of fits.frame fits.save hsrc', hc, ?_⟩
          simp only [loc_cert]
          split at hid'
          · rename_i hnone
            cases hid'
            exact .inl ⟨indexOf_none hnone, hl⟩
          · rename_i j hj
            exact .inr ⟨j, id', indexOf_some hj, hid', hl⟩
        · cases hc
      · cases hc
    · cases hlocs
  · cases h

theorem chainOk_of (fits : Fits fx prog g) {i k c key : Nat} (gpr : key < 32) {d : ssa.BlockId}
    {da : List ssa.ValId} : ∀ (cases : List ssa.SwitchCase) (p : Nat),
      chainRow fx i k c key d da cases p = true →
      ChainOk fx.ops key (ArmOk fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows)
        (base + i) fx.ops (seg fx.ops k c)) d da cases p
  | [], _, h => armOk_of fits h
  | x :: xs, p, h => by
    simp only [chainRow] at h
    split at h
    · rename_i w hw
      split at h
      · rename_i eq ne hcmp
        simp only [Bool.and_eq_true] at h
        exact ⟨w, eq, ne, switchWord_of hw, cmpAt_of fits.labels gpr hcmp, armOk_of fits h.1,
          chainOk_of fits gpr xs ne h.2⟩
      · cases h
    · cases h

theorem switchRowOk_of (fits : Fits fx prog g) {i : Nat} {val : ssa.ValId} {kind : ssa.SwitchKind}
    {cases : List ssa.SwitchCase} {d : ssa.BlockId} {da : List ssa.ValId}
    (hk : fx.opAtR i ≠ NONE) (h : switchRow fx i val kind cases d da = true) :
    kind = .Exact ∧ SwitchRowOk fx.arch abiReal prog g
      (toFuncCert fx.f modAtom base entry fx.rows) (base + i) val cases d da := by
  simp only [switchRow, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hkind, hty⟩, hne⟩, h⟩ := h
  refine ⟨by cases kind <;> simp_all, ?_⟩
  split at h
  · rename_i key imm hcmp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hheld, gpr⟩, hmo⟩, hchain⟩ := h
    obtain ⟨hl, mok⟩ := movesOk_of fits.frame fits.save hmo
    have hkm := le_movesEnd fx.ops (fx.opAtR i)
    refine ⟨fx.ops, fx.opAtR i, seg fx.ops (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)), key.val,
      fits.hops, opAt_cert hk, seg_laid, mok, ?_, tyIs_of hty, ?_, ?_⟩
    · split at hheld
      · rename_i l hloc
        simp only [decide_eq_true_eq] at hheld
        exact ⟨l, by rw [loc_cert]; exact hloc, hheld⟩
      · cases hheld
    · intro e; subst e; simp at hne
    · rw [seg_length hkm hl, show fx.opAtR i + (movesEnd fx.ops (fx.opAtR i) - fx.opAtR i) =
        movesEnd fx.ops (fx.opAtR i) by omega]
      exact chainOk_of fits gpr cases _ hchain
  · cases h

/-- A checked edge: the target's row, and every value located there that is not a parameter is
located at the switch. -/
theorem armRow_flow {i k c s : Nat} {target : ssa.BlockId} {args : List ssa.ValId}
    (h : armRow fx i k c s target args = true) : ∃ tblk tr0 tr,
      fx.f.blocks.val[target.val]? = some tblk ∧ fx.blockRow[target.val]? = some tr0 ∧
      fx.row tr0 = some tr ∧ flowEdgeOk fx i tblk.params.val tr = true := by
  unfold armRow at h
  split at h
  · rename_i tblk tpc htb htr
    simp only [Bool.and_eq_true] at h
    obtain ⟨-, hlocs⟩ := h
    split at hlocs
    · rename_i r2 hr2
      refine ⟨tblk, tpc, r2, htb, htr, hr2, ?_⟩
      simp only [flowEdgeOk, List.all_eq_true, Bool.or_eq_true] at hlocs ⊢
      intro e he
      have hc := hlocs e he
      simp only [armLocOk, Bool.and_eq_true] at hc
      obtain ⟨-, hc⟩ := hc
      cases hidx : indexOf tblk.params.val e.id with
      | none =>
        right
        rw [hidx] at hc
        simp only at hc
        split at hc
        · rename_i l hl; simp [hl]
        · cases hc
      | some j =>
        left
        simp only [List.any_eq_true, decide_eq_true_eq]
        exact ⟨e.id, List.mem_of_getElem? (indexOf_some hidx), rfl⟩
    · cases hlocs
  · cases h

theorem chainRow_arms {i k c key : Nat} {d : ssa.BlockId} {da : List ssa.ValId} :
    ∀ (cases : List ssa.SwitchCase) (p : Nat), chainRow fx i k c key d da cases p = true →
      ∀ target args, (target, args) ∈
          cases.map (fun c => (c.target, c.args.val)) ++ [(d, da)] →
        ∃ s, armRow fx i k c s target args = true
  | [], p, h, target, args, mem => by
    simp only [List.map_nil, List.nil_append, List.mem_singleton, Prod.mk.injEq] at mem
    obtain ⟨rfl, rfl⟩ := mem
    exact ⟨p, h⟩
  | x :: xs, p, h, target, args, mem => by
    simp only [chainRow] at h
    split at h
    · split at h
      · simp only [Bool.and_eq_true] at h
        simp only [List.map_cons, List.cons_append, List.mem_cons, Prod.mk.injEq] at mem
        rcases mem with ⟨rfl, rfl⟩ | mem
        · exact ⟨_, h.1⟩
        · exact chainRow_arms xs _ h.2 target args mem
      · cases h
    · cases h

theorem switchRow_flow {i : Nat} {val : ssa.ValId} {kind : ssa.SwitchKind}
    {cases : List ssa.SwitchCase} {d : ssa.BlockId} {da : List ssa.ValId}
    (h : switchRow fx i val kind cases d da = true) {target : ssa.BlockId} {args : List ssa.ValId}
    (mem : (target, args) ∈ cases.map (fun c => (c.target, c.args.val)) ++ [(d, da)]) :
    ∃ tblk tr0 tr, fx.f.blocks.val[target.val]? = some tblk ∧
      fx.blockRow[target.val]? = some tr0 ∧ fx.row tr0 = some tr ∧
      flowEdgeOk fx i tblk.params.val tr = true := by
  simp only [switchRow, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨s, hs⟩ := chainRow_arms cases _ h.2 target args mem
    exact armRow_flow hs
  · cases h

/-! ## `cmp_branch` -/

/-- `exact_compare`. -/
def exactCompare : ssa.SsaInstr → Option (ssa.ValId × ssa.ValId × ssa.ValId)
  | .Prim dsts (.Cmp .EqExact) args none =>
    match dsts.val, args.val with
    | [c], [x, k] => some (c, x, k)
    | _, _ => none
  | _ => none

/-- `fused_compare`: the comparison that the block's `Branch` tests, its last instruction. -/
def fusedCompare (blk : ssa.SsaBlock) : Option (ssa.ValId × ssa.ValId × ssa.ValId) :=
  match blk.term, blk.instrs.val[blk.instrs.val.length - 1]? with
  | .Branch cond _ _ _ _, some ins =>
    match exactCompare ins with
    | some (c, x, k) => if c.val = cond.val then some (c, x, k) else none
    | none => none
  | _, _ => none

/-- `cmp_row`. -/
def cmpRow (fx : Fx) (i : Nat) (c x k : ssa.ValId) (yes : ssa.BlockId) (ys : List ssa.ValId)
    (no : ssa.BlockId) (ns : List ssa.ValId) : Bool :=
  fx.tyIs c .Bool && fx.tyIs x .Term && fx.tyIs k .Term && (fx.loc i c).isNone &&
    match fx.loc i k with
    | some (.imm w) => decide (w &&& 3#64 = 3#64) &&
      match fx.ops[movesEnd fx.ops (fx.opAtR i)]? with
      | some (.CmpRI key _) =>
        (match fx.loc i x with
          | some l => decide (fx.msrc (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) (.reg key.val) =
              Src.ofVLoc l)
          | none => false) &&
          decide (key.val < 32) && fx.movesOk (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) &&
          (match switchCmp fx.ops fx.labels (movesEnd fx.ops (fx.opAtR i)) key.val w with
            | some (eq, ne) =>
              armRow fx i (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) eq yes ys &&
                armRow fx i (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)) ne no ns
            | none => false)
      | _ => false
    | _ => false

/-- `prim_row`: instruction `k` of `blk`, a `Prim`, is the comparison the block's `Branch` tests. -/
def primRow (fx : Fx) (i : Nat) (blk : ssa.SsaBlock) (k : Nat) : Bool :=
  decide (k + 1 = blk.instrs.val.length) &&
    match fusedCompare blk, blk.term with
    | some (c, x, k'), .Branch _ yes ys no ns => cmpRow fx i c x k' yes ys.val no ns.val
    | _, _ => false

/-- `branch_row`: a `Branch`'s own row has no code and no location. -/
def branchRow (r : RowC) (blk : ssa.SsaBlock) : Bool :=
  decide (r.opAt = NONE) && decide (r.retOpAt = NONE) && r.loc.isEmpty && r.locAcross.isEmpty &&
    (fusedCompare blk).isSome

def isBranch : ssa.SsaTerm → Bool
  | .Branch .. => true
  | _ => false

theorem exactCompare_some {ins : ssa.SsaInstr} {c x k : ssa.ValId}
    (h : exactCompare ins = some (c, x, k)) : ∃ dsts args, ins = .Prim dsts (.Cmp .EqExact) args none ∧
      dsts.val = [c] ∧ args.val = [x, k] := by
  unfold exactCompare at h
  split at h
  · rename_i dsts args
    split at h
    · rename_i hd ha
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨dsts, args, rfl, hd, ha⟩
    · cases h
  · cases h

theorem fusedCompare_some {blk : ssa.SsaBlock} {c x k : ssa.ValId}
    (h : fusedCompare blk = some (c, x, k)) : ∃ dsts args yes ys no ns,
      blk.instrs.val[blk.instrs.val.length - 1]? = some (.Prim dsts (.Cmp .EqExact) args none) ∧
      dsts.val = [c] ∧ args.val = [x, k] ∧ blk.term = .Branch c yes ys no ns := by
  unfold fusedCompare at h
  split at h
  · rename_i cond yes ys no ns ins ht hi
    split at h
    · rename_i c' x' k' he
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain rfl : c' = cond := UScalar.eq_of_val_eq hc
        obtain ⟨dsts, args, rfl, hd, ha⟩ := exactCompare_some he
        exact ⟨dsts, args, yes, ys, no, ns, hi, hd, ha, ht⟩
      · cases h
    · cases h
  · cases h

/-- `cmp_row` accepting, with a `Branch` row that has no boundary, is `CmpRowOk`. -/
theorem cmpRowOk_of (fits : Fits fx prog g) {i : Nat} {c x k : ssa.ValId} {yes no : ssa.BlockId}
    {ys ns : List ssa.ValId} (hk : fx.opAtR i ≠ NONE) (bare : fx.opAtR (i + 1) = NONE)
    (h : cmpRow fx i c x k yes ys no ns = true) :
    CmpRowOk fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows) (base + i) c x k
      yes ys no ns := by
  simp only [cmpRow, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨tc, tx⟩, tk⟩, hnone⟩, h⟩ := h
  split at h
  · rename_i w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨himm, h⟩ := h
    split at h
    · rename_i key imm hcmp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hheld, gpr⟩, hmo⟩, h⟩ := h
      split at h
      · rename_i eq ne hsw
        simp only [Bool.and_eq_true] at h
        obtain ⟨hl, mok⟩ := movesOk_of fits.frame fits.save hmo
        have hkm := le_movesEnd fx.ops (fx.opAtR i)
        refine ⟨tyIs_of tc, tyIs_of tx, tyIs_of tk, ?_, ?_, fx.ops, fx.opAtR i,
          seg fx.ops (fx.opAtR i) (movesEnd fx.ops (fx.opAtR i)), key.val, w, eq, ne,
          fits.hops, opAt_cert hk, seg_laid, mok, ?_, ?_, himm, ?_, armOk_of fits h.1,
          armOk_of fits h.2⟩
        · rw [loc_cert]; simpa using hnone
        · rw [Nat.add_assoc, opAt_cert', bare]; simp [opt]
        · split at hheld
          · rename_i l hloc
            simp only [decide_eq_true_eq] at hheld
            exact ⟨l, by rw [loc_cert]; exact hloc, hheld⟩
          · cases hheld
        · rw [loc_cert]; exact hw
        · rw [seg_length hkm hl, show fx.opAtR i + (movesEnd fx.ops (fx.opAtR i) - fx.opAtR i) =
            movesEnd fx.ops (fx.opAtR i) by omega]
          exact cmpAt_of fits.labels gpr hsw
      · cases h
    · cases h
  · cases h

theorem cmpRow_locs {i : Nat} {c x k : ssa.ValId} {yes no : ssa.BlockId} {ys ns : List ssa.ValId}
    (h : cmpRow fx i c x k yes ys no ns = true) :
    (fx.loc i x).isSome ∧ (fx.loc i k).isSome := by
  simp only [cmpRow, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · rename_i w hw
    simp only [Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    split at h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hx, -⟩, -⟩, -⟩ := h
      split at hx
      · rename_i l hl; simp [hl, hw]
      · cases hx
    · cases h
  · cases h

/-- `all_located`. -/
def allLocated (fx : Fx) (i : Nat) (vs : List ssa.ValId) : Bool := vs.all (fun v => (fx.loc i v).isSome)

/-- `uses_term_ok`. -/
def usesTermOk (fx : Fx) (i : Nat) : ssa.SsaTerm → Bool
  | .Jump _ args => allLocated fx i args.val
  | .Return vs => allLocated fx i vs.val
  | .Raise _ r => (fx.loc i r).isSome
  | .TailCallBif _ _ args => allLocated fx i args.val
  | .TailCallDirect _ args => allLocated fx i args.val
  | .Switch v _ cases _ da => (fx.loc i v).isSome && allLocated fx i da.val &&
    cases.val.all (fun c => allLocated fx i c.args.val)
  | _ => true

/-- `check_row` (`b` the block, `k` the position in it, `i` the row). -/
def checkRow (fx : Fx) (atoms : List String) (fns : List ssa.SsaFunction) (b k i : Nat) : Bool :=
  match fx.f.blocks.val[b]?, fx.row i with
  | some blk, some r =>
    if k = blk.instrs.val.length ∧ isBranch blk.term = true then branchRow r blk else
    rowShape fx r &&
      match blk.instrs.val[k]? with
      | some ins =>
        (match fx.row (i + 1) with
          | some r2 => flowInstrOk fx i ins r2
          | none => false) &&
          (match ins with
            | ssa.SsaInstr.RedsCheck _ => redsRow fx i
            | ssa.SsaInstr.ConstLiteral dst lit => litRow fx i dst lit.val
            | ssa.SsaInstr.ConsHead dst list => consRow fx i dst list false
            | ssa.SsaInstr.ConsTail dst list => consRow fx i dst list true
            | ssa.SsaInstr.Prim _ _ _ _ => primRow fx i blk k
            | _ => silentRow fx i ins)
      | none =>
        usesTermOk fx i blk.term &&
          match blk.term with
          | ssa.SsaTerm.Jump target args =>
            (match fx.f.blocks.val[target.val]?, fx.blockRow[target.val]? with
              | some tblk, some tr0 =>
                (match fx.row tr0 with
                  | some tr => flowEdgeOk fx i tblk.params.val tr
                  | none => false) &&
                  jumpRow fx i tblk.params.val args.val tr0
              | _, _ => false)
          | ssa.SsaTerm.Return vs => returnRow fx i vs.val
          | ssa.SsaTerm.Raise tag reason => raiseRow fx i tag.val reason
          | ssa.SsaTerm.TailCallBif m f args => tailBifRow fx atoms i m.val f.val args.val
          | ssa.SsaTerm.TailCallDirect callee args => tailDirectRow fx fns i callee.val args.val
          | ssa.SsaTerm.Switch v kind cases d da => switchRow fx i v kind cases.val d da.val
          | _ => false
  | _, _ => false

/-- `check_block`. -/
def checkBlock (fx : Fx) (atoms : List String) (fns : List ssa.SsaFunction) (b : Nat) : Bool :=
  match fx.f.blocks.val[b]? with
  | some blk => (List.range (blk.instrs.val.length + 1)).all
      (fun k => checkRow fx atoms fns b k (fx.blockRow[b]?.getD NONE + k))
  | none => false

/-- `check_func_cert`, after building `Fx` (`Fits`): the row count, the parity, the frame fits,
the entry, every block, and every StackMap root in the frame (`roots_in_frame`, once per
function). -/
def checkFunc (fx : Fx) (atoms : List String) (fns : List ssa.SsaFunction) : Bool :=
  decide (fx.f.blocks.val ≠ []) && decide (fx.rows.length = blockPc fx.f 0 fx.f.blocks.val.length) &&
    decide (fx.frame = 0 ∨ (fx.frame + fx.arch.raPush) % 16 = 0) &&
    decide (fx.frame = 0 ∨ (fx.save ≤ fx.frame ∧ fx.frame < 2 ^ 31)) && entryCert fx &&
    (List.range fx.f.blocks.val.length).all (checkBlock fx atoms fns) &&
    rootsInFrameB fx

/-- A checked function has every StackMap root in its frame. -/
theorem checkFunc_rootsInFrame {fx : Fx} {atoms : List String} {fns : List ssa.SsaFunction}
    (h : checkFunc fx atoms fns = true) : rootsInFrameB fx = true := by
  simp only [checkFunc, Bool.and_eq_true] at h
  exact h.2

/-! ### The row layout -/

theorem blockPc_succ (f : ssa.SsaFunction) {b : Nat} {blk : ssa.SsaBlock}
    (hb : f.blocks.val[b]? = some blk) :
    blockPc f 0 (b + 1) = blockPc f 0 b + blk.instrs.val.length + 1 := by
  unfold blockPc
  rw [List.take_succ, hb]
  simp [List.foldl_append]

theorem row_decomp (f : ssa.SsaFunction) {i : Nat} (hi : i < blockPc f 0 f.blocks.val.length) :
    ∃ b blk k, f.blocks.val[b]? = some blk ∧ k ≤ blk.instrs.val.length ∧ i = blockPc f 0 b + k := by
  suffices h : ∀ n, n ≤ f.blocks.val.length → i < blockPc f 0 n →
      ∃ b blk k, f.blocks.val[b]? = some blk ∧ k ≤ blk.instrs.val.length ∧ i = blockPc f 0 b + k from
    h _ (le_refl _) hi
  intro n
  induction n with
  | zero => intro _ h; simp [blockPc] at h
  | succ n ih =>
    intro hn h
    have hb : f.blocks.val[n]? = some f.blocks.val[n] := List.getElem?_eq_getElem (by omega)
    by_cases hlt : i < blockPc f 0 n
    · exact ih (by omega) hlt
    · rw [blockPc_succ f hb] at h
      exact ⟨n, _, i - blockPc f 0 n, hb, by omega, by omega⟩

/-- Every row is checked. -/
theorem checked_at {atoms : List String} {fns : List ssa.SsaFunction} (fits : Fits fx prog g)
    (h : (List.range fx.f.blocks.val.length).all (checkBlock fx atoms fns) = true)
    {b k : Nat} {blk : ssa.SsaBlock} (hb : fx.f.blocks.val[b]? = some blk)
    (hk : k ≤ blk.instrs.val.length) :
    checkRow fx atoms fns b k (blockPc fx.f 0 b + k) = true := by
  have hbl := lt_of_get?_some hb
  simp only [List.all_eq_true, List.mem_range] at h
  have hc := h b hbl
  simp only [checkBlock, hb, List.all_eq_true, List.mem_range] at hc
  have := hc k (by omega)
  rwa [fits.blockRow b hbl, Option.getD_some] at this

/-! ### One row -/

/-- **The local part of a certified tail call row**: `TailDirectRowOk` against any certificate of
the callee whose function and entry are the program's (the callee's own certificate and the link
are the program's, not this function's). -/
def LocalTail (fx : Fx) (fns : List ssa.SsaFunction) (prog : Prog) (tbl : AbiTable W) (g : Nat)
    (fc : FuncCert) (pc : Nat) : Prop :=
  ∃ (id : ssa.FuncId) (args : alloc.vec.Vec ssa.ValId), fc.TermAt pc (.TailCallDirect id args) ∧
    ∀ fc' : FuncCert, fns[id.val]? = some fc'.fn →
      (fc'.fn.blocks.val[0]?).map (fun b => b.params.val) = some fc'.entry →
      TailDirectRowOk fx.arch abiReal prog tbl g fc pc id.val fc' args.val ∧ fc'.fn.conv = .Boxed

theorem silent_forms {ins : ssa.SsaInstr} (h : (isLine ins || (constDst ins).isSome) = true) :
    (∃ n, ins = .Line n) ∨ (∃ d n, ins = .ConstSmall d n) ∨ (∃ d a, ins = .ConstAtom d a) ∨
      (∃ d, ins = .ConstNil d) := by
  cases ins <;> simp_all [isLine, constDst]

theorem exceptionClass_of {tag : U64} (h : 1 ≤ tag.val ∧ tag.val ≤ 3) :
    ∃ c, exceptionClass tag = some c := by
  unfold exceptionClass
  have : tag.val = 1 ∨ tag.val = 2 ∨ tag.val = 3 := by omega
  rcases this with e | e | e <;> rw [e] <;> exact ⟨_, rfl⟩

theorem rankFn_at (i : Nat) : rankFn fx base (base + i) = fx.rank i := by
  simp [rankFn]

/-- **A checked row is an F0 row** (`RowCert`) **or the local part of a tail call**. -/
theorem checkRow_sound {W : Type} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {atoms : List String} {fns : List ssa.SsaFunction} {code : Program}
    (fits : Fits fx prog g) (pf : ProgFits atoms prog thunkOf unpack) (ff : FuncsFit fns thunkOf)
    (hexp : ∀ m f n, F0Builtin (prog.atomName m) (prog.atomName f) n → code.exports m f n = .builtin)
    {b k : Nat} {blk : ssa.SsaBlock} (hb : fx.f.blocks.val[b]? = some blk)
    (hk : k ≤ blk.instrs.val.length) (ho : fx.opAtR (blockPc fx.f 0 b + k) ≠ NONE)
    (bare : isBranch blk.term = true → fx.opAtR (blockPc fx.f 0 b + blk.instrs.val.length) = NONE)
    (h : checkRow fx atoms fns b k (blockPc fx.f 0 b + k) = true) :
    RowCert fx.arch abiReal prog (abiTable (W := W) fx.arch thunkOf unpack exportOf) unpack code g
        (toFuncCert fx.f modAtom base entry fx.rows) (rankFn fx base) (blockPc fx.f base b + k) ∨
      LocalTail fx fns prog (abiTable (W := W) fx.arch thunkOf unpack exportOf) g
        (toFuncCert fx.f modAtom base entry fx.rows) (blockPc fx.f base b + k) ∨
      LitRowShape fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows)
        (blockPc fx.f base b + k) ∨
      ConsRowCert fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows)
        (blockPc fx.f base b + k) ∨
      SwitchRowCert fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows)
        (blockPc fx.f base b + k) ∨
      CmpRowCert fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows)
        (blockPc fx.f base b + k) := by
  have hpc : blockPc fx.f base b + k = base + (blockPc fx.f 0 b + k) := by
    rw [blockPc_add]; omega
  have bare' : isBranch blk.term = true → k + 1 = blk.instrs.val.length →
      fx.opAtR (blockPc fx.f 0 b + k + 1) = NONE := fun hb' hk' => by
    rw [Nat.add_assoc, hk']; exact bare hb'
  generalize hi : blockPc fx.f 0 b + k = i at h hpc ho bare'
  rw [hpc]
  cases hr : fx.row i with
  | none => simp [checkRow, hb, hr] at h
  | some r =>
    simp only [checkRow, hb, hr] at h
    split at h
    · simp only [branchRow, Bool.and_eq_true, decide_eq_true_eq] at h
      exact absurd (by simp only [Fx.opAtR, hr]; exact h.1.1.1.1) ho
    simp only [Bool.and_eq_true] at h
    obtain ⟨-, h⟩ := h
    have hk0 := ho
    cases hins : blk.instrs.val[k]? with
    | some ins =>
      rw [hins] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨-, h⟩ := h
      have instrAt : (toFuncCert fx.f modAtom base entry fx.rows).InstrAt (base + i) ins :=
        ⟨b, blk, k, hb, hins, by show base + i = blockPc fx.f base b + k; rw [blockPc_add]; omega⟩
      split at h
      · rename_i cost
        obtain ⟨moves, rok, cold, rank⟩ := redsRowOk_of (W := W) (thunkOf := thunkOf) (unpack := unpack)
          (exportOf := exportOf) (modAtom := modAtom) (base := base) (entry := entry) fits hk0 h
        refine .inl (.inr (.inr (.inl ⟨cost, fx.ops, moves, fx.opAtR i, instrAt, rok, cold, ?_⟩)))
        intro he
        rw [show base + i + 1 = base + (i + 1) by omega, rankFn_at, rankFn_at]
        exact rank he
      · rename_i dst lit
        obtain ⟨lok, -⟩ := litRowOk_of (modAtom := modAtom) (base := base) (entry := entry) fits hk0 h
        exact .inr (.inr (.inl ⟨dst, lit, instrAt, lok⟩))
      · rename_i dst list
        exact .inr (.inr (.inr (.inl ⟨dst, list, false, instrAt,
          consRowOk_of (modAtom := modAtom) (base := base) (entry := entry) fits hk0 h⟩)))
      · rename_i dst list
        exact .inr (.inr (.inr (.inl ⟨dst, list, true, instrAt,
          consRowOk_of (modAtom := modAtom) (base := base) (entry := entry) fits hk0 h⟩)))
      · simp only [primRow, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hlast, h⟩ := h
        split at h
        · rename_i c x k' cond yes ys no ns hfc hterm
          obtain ⟨dsts, args, yes', ys', no', ns', hi', hd, ha, ht⟩ := fusedCompare_some hfc
          rw [hterm] at ht; cases ht
          rw [show blk.instrs.val.length - 1 = k by omega, hins] at hi'
          cases hi'
          have termAt : (toFuncCert fx.f modAtom base entry fx.rows).TermAt (base + i + 1)
              (.Branch c yes ys no ns) :=
            ⟨b, blk, hb, hterm, by
              show base + i + 1 = blockPc fx.f base b + _; rw [blockPc_add]; omega⟩
          exact .inr (.inr (.inr (.inr (.inr ⟨_, _, c, x, k', yes, ys, no, ns, instrAt, hd, ha,
            termAt, cmpRowOk_of (modAtom := modAtom) (base := base) (entry := entry) fits hk0
              (bare' (by rw [hterm]; rfl) hlast) h⟩))))
        · cases h
      · obtain ⟨sok, rank, typed⟩ := silentRowOk_of (modAtom := modAtom) (base := base) (entry := entry) h
        have rank' : rankFn fx base (base + i + 1) < rankFn fx base (base + i) := by
          rw [show base + i + 1 = base + (i + 1) by omega, rankFn_at, rankFn_at]; exact rank
        have hform : (isLine ins || (constDst ins).isSome) = true := by
          simp only [silentRow, Bool.and_eq_true] at h; exact h.1.1.1.1
        rcases silent_forms hform with ⟨n, rfl⟩ | ⟨d, n, rfl⟩ | ⟨d, a, rfl⟩ | ⟨d, rfl⟩
        · exact .inl (.inl ⟨n, instrAt, sok, rank'⟩)
        · exact .inl (.inr (.inl ⟨d, _, ⟨fun _ => none, fun _ => none⟩, .inl ⟨n, rfl⟩,
            typed rfl _, instrAt, sok, rank'⟩))
        · exact .inl (.inr (.inl ⟨d, _, ⟨fun _ => none, fun _ => none⟩, .inr (.inl ⟨a, rfl⟩),
            typed rfl _, instrAt, sok, rank'⟩))
        · exact .inl (.inr (.inl ⟨d, _, ⟨fun _ => none, fun _ => none⟩, .inr (.inr rfl),
            typed rfl _, instrAt, sok, rank'⟩))
    | none =>
      rw [hins] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨-, h⟩ := h
      have hkl : k = blk.instrs.val.length := by
        apply Nat.le_antisymm hk
        apply Classical.byContradiction; intro hn
        rw [List.getElem?_eq_getElem (by omega)] at hins; cases hins
      have termAt : ∀ t, blk.term = t → (toFuncCert fx.f modAtom base entry fx.rows).TermAt (base + i) t :=
        fun t ht => ⟨b, blk, hb, ht, by show base + i = blockPc fx.f base b + _; rw [blockPc_add]; omega⟩
      split at h
      · rename_i target args ht
        split at h
        · rename_i tblk tr0 htb htr
          simp only [Bool.and_eq_true] at h
          obtain ⟨-, hj⟩ := h
          have htl := lt_of_get?_some htb
          have e0 : tr0 = blockPc fx.f 0 target.val := by
            have := fits.blockRow _ htl
            rw [htr] at this; exact Option.some.inj this
          obtain ⟨empty, jok, nd, typed, rank⟩ := jumpRowOk_of (modAtom := modAtom) (base := base)
            (entry := entry) fits hk0 hj
          have ebp : blockPc (toFuncCert fx.f modAtom base entry fx.rows).fn
              (toFuncCert fx.f modAtom base entry fx.rows).base target.val = base + tr0 := by
            show blockPc fx.f base target.val = _
            rw [blockPc_add, e0]
          refine .inl (.inr (.inr (.inr (.inl ⟨target, args, tblk, empty, termAt _ ht, htb, ?_, nd,
            typed, ?_⟩))))
          · rw [ebp]; exact jok
          · intro he; rw [ebp, rankFn_at, rankFn_at]; exact rank he
        · cases h
      · rename_i vs ht
        rcases hvs : vs.val with _ | ⟨v, _ | ⟨w, rest⟩⟩
        · rw [hvs] at h; simp [returnRow] at h
        · rw [hvs] at h
          exact .inl (.inr (.inr (.inr (.inr (.inl ⟨vs, v, termAt _ ht, hvs,
            returnRowOk_of (modAtom := modAtom) (base := base) (entry := entry) fits hk0 h⟩)))))
        · rw [hvs] at h; simp [returnRow] at h
      · rename_i tag reason ht
        have hcls : 1 ≤ tag.val ∧ tag.val ≤ 3 := by
          simp only [raiseRow, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1
        obtain ⟨c, hc⟩ := exceptionClass_of hcls
        exact .inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨tag, reason, c, termAt _ ht, hc,
          raiseRowOk_of (modAtom := modAtom) (base := base) (entry := entry) fits hk0 hc h⟩))))))
      · rename_i m f args ht
        unfold tailBifRow at h
        split at h
        · obtain ⟨tok, fb⟩ := tailBifDirectRowOk_of (W := W) (exportOf := exportOf)
            (modAtom := modAtom) (base := base) (entry := entry) fits pf hk0 h
          exact .inl (.inr (.inr (.inr (.inr (.inr (.inr ⟨m, f, args, termAt _ ht, .inr tok, fb,
            hexp _ _ _ fb⟩))))))
        · obtain ⟨tok, fb⟩ := tailMfaRowOk_of (W := W) (exportOf := exportOf) (modAtom := modAtom)
            (base := base) (entry := entry) fits pf hk0 h
          exact .inl (.inr (.inr (.inr (.inr (.inr (.inr ⟨m, f, args, termAt _ ht, .inl tok, fb,
            hexp _ _ _ fb⟩))))))
      · rename_i callee args ht
        exact .inr (.inl ⟨callee, args, termAt _ ht, fun fc' hfn hent =>
          tailDirectRowOk_of (modAtom := modAtom) (base := base) (entry := entry) fits ff hk0 hfn hent h⟩)
      · rename_i v kind cases d da ht
        obtain ⟨rfl, sok⟩ := switchRowOk_of (modAtom := modAtom) (base := base) (entry := entry) fits
          hk0 h
        exact .inr (.inr (.inr (.inr (.inl ⟨v, cases, d, da, termAt _ ht, sok⟩))))
      · cases h

/-! ### The function: `Cert.WellFormed` -/

/-- Rows of `toFuncCert` come from rows of the certificate. -/
theorem row_of_bind {α : Type} {pc : Nat} {F : RowC → Option α} {x : α}
    (h : (if base ≤ pc then (fx.rows[pc - base]?).bind F else none) = some x) :
    ∃ i r, pc = base + i ∧ fx.row i = some r ∧ F r = some x := by
  split at h
  · rename_i hle
    cases hr : fx.rows[pc - base]? with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h
      exact ⟨pc - base, r, by omega, hr, h⟩
  · cases h

/-- `check_row` passed: its row exists, has no return point, nothing across and good locations; it
is a boundary, or the row of a `Branch` (fused with the comparison before it). -/
theorem checkRow_shape {atoms : List String} {fns : List ssa.SsaFunction} {b k i : Nat}
    (h : checkRow fx atoms fns b k i = true) : ∃ blk r, fx.f.blocks.val[b]? = some blk ∧
      fx.row i = some r ∧ r.retOpAt = NONE ∧ r.locAcross = [] ∧
      (∀ j < r.loc.length, rowLocOk fx r.loc j = true) ∧
      (r.opAt ≠ NONE ∨ (r.opAt = NONE ∧ k = blk.instrs.val.length ∧ isBranch blk.term = true)) := by
  unfold checkRow at h
  split at h
  · rename_i blk r hb hr
    split at h
    · rename_i hbr
      simp only [branchRow, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      obtain ⟨⟨⟨⟨ho, hret⟩, hloc⟩, hacr⟩, -⟩ := h
      exact ⟨blk, r, hb, hr, hret, hacr, by simp [hloc], .inr ⟨ho, hbr⟩⟩
    · simp only [Bool.and_eq_true] at h
      obtain ⟨hs, -⟩ := h
      simp only [rowShape, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.all_eq_true,
        List.mem_range] at hs
      exact ⟨blk, r, hb, hr, hs.1.1.2, hs.1.2, hs.2, .inl hs.1.1.1.1⟩
  · cases h

theorem consRow_loc {i : Nat} {dst list : ssa.ValId} {tail : Bool}
    (h : consRow fx i dst list tail = true) : (fx.loc i list).isSome := by
  simp only [consRow, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨-, hb⟩, -⟩ := h
    split at hb
    · rename_i l hl; simp [hl]
    · cases hb
  · cases h

/-- `check_row` at an instruction: the flow check and the instruction's form. -/
theorem checkRow_instr {atoms : List String} {fns : List ssa.SsaFunction} {b k i : Nat}
    {blk : ssa.SsaBlock} {ins : ssa.SsaInstr} (hb : fx.f.blocks.val[b]? = some blk)
    (hins : blk.instrs.val[k]? = some ins) (h : checkRow fx atoms fns b k i = true) :
    (∃ r2, fx.row (i + 1) = some r2 ∧ flowInstrOk fx i ins r2 = true) ∧
      ((∃ c, ins = .RedsCheck c) ∨ (∃ d l, ins = .ConstLiteral d l) ∨
        (∃ d l, (ins = .ConsHead d l ∨ ins = .ConsTail d l) ∧ (fx.loc i l).isSome) ∨
        (∃ d args, ins = .Prim d (.Cmp .EqExact) args none ∧ ∀ id ∈ args.val, (fx.loc i id).isSome) ∨
        (isLine ins || (constDst ins).isSome) = true) := by
  cases hr : fx.row i with
  | none => simp [checkRow, hb, hr] at h
  | some r =>
    have hlt := lt_of_get?_some hins
    simp only [checkRow, hb, hr] at h
    rw [if_neg (fun hx => by omega)] at h
    simp only [hins, Bool.and_eq_true] at h
    obtain ⟨-, h2, h3⟩ := h
    refine ⟨?_, ?_⟩
    · split at h2
      · rename_i r2 hr2; exact ⟨r2, hr2, h2⟩
      · cases h2
    · split at h3
      · rename_i c; exact .inl ⟨c, rfl⟩
      · rename_i d l; exact .inr (.inl ⟨d, l, rfl⟩)
      · rename_i d l; exact .inr (.inr (.inl ⟨d, l, .inl rfl, consRow_loc h3⟩))
      · rename_i d l; exact .inr (.inr (.inl ⟨d, l, .inr rfl, consRow_loc h3⟩))
      · simp only [primRow, Bool.and_eq_true, decide_eq_true_eq] at h3
        obtain ⟨hlast, h3⟩ := h3
        split at h3
        · rename_i c x k' cond yes ys no ns hfc hterm
          obtain ⟨dsts, args, -, -, -, -, hi', -, ha, -⟩ := fusedCompare_some hfc
          rw [show blk.instrs.val.length - 1 = k by omega, hins] at hi'
          cases hi'
          obtain ⟨lx, lk⟩ := cmpRow_locs h3
          refine .inr (.inr (.inr (.inl ⟨_, _, rfl, fun id hid => ?_⟩)))
          rw [ha] at hid
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
          rcases hid with rfl | rfl
          · exact lx
          · exact lk
        · cases h3
      · simp only [silentRow, Bool.and_eq_true] at h3
        exact .inr (.inr (.inr (.inr h3.1.1.1.1)))

/-- The terminators `check_row` accepts. -/
def termAccepted : ssa.SsaTerm → Bool
  | .Jump .. | .Return .. | .Raise .. | .TailCallBif .. | .TailCallDirect .. | .Switch .. => true
  | _ => false

/-- `check_row` at a terminator: the uses, the form, and the flow check of every edge. -/
theorem checkRow_term {atoms : List String} {fns : List ssa.SsaFunction} {b k i : Nat}
    {blk : ssa.SsaBlock} (hb : fx.f.blocks.val[b]? = some blk)
    (hins : blk.instrs.val[k]? = none) (ho : fx.opAtR i ≠ NONE)
    (h : checkRow fx atoms fns b k i = true) :
    usesTermOk fx i blk.term = true ∧ termAccepted blk.term = true ∧
      ∀ target args, (target, args) ∈ termEdges blk.term → ∃ tblk tr0 tr,
        fx.f.blocks.val[target.val]? = some tblk ∧ fx.blockRow[target.val]? = some tr0 ∧
        fx.row tr0 = some tr ∧ flowEdgeOk fx i tblk.params.val tr = true := by
  cases hr : fx.row i with
  | none => simp [checkRow, hb, hr] at h
  | some r =>
    simp only [checkRow, hb, hr] at h
    split at h
    · simp only [branchRow, Bool.and_eq_true, decide_eq_true_eq] at h
      exact absurd (by simp only [Fx.opAtR, hr]; exact h.1.1.1.1) ho
    simp only [hins, Bool.and_eq_true] at h
    obtain ⟨-, hu, h⟩ := h
    refine ⟨hu, ?_, ?_⟩
    · cases ht : blk.term <;> simp only [ht] at h ⊢ <;> first | rfl | simp at h
    · intro target args mem
      cases ht : blk.term with
      | Jump t a =>
        rw [ht] at h mem
        simp only [termEdges, List.mem_singleton, Prod.mk.injEq] at mem
        obtain ⟨rfl, rfl⟩ := mem
        simp only at h
        split at h
        · rename_i tblk tr0 htb htr
          simp only [Bool.and_eq_true] at h
          obtain ⟨hf, -⟩ := h
          split at hf
          · rename_i tr htr'
            exact ⟨tblk, tr0, tr, htb, htr, htr', hf⟩
          · cases hf
        · cases h
      | Switch v kind cases d da =>
        rw [ht] at h mem
        exact switchRow_flow h mem
      | Branch _ _ _ _ _ => rw [ht] at h; simp at h
      | _ => rw [ht] at mem; simp [termEdges] at mem

theorem constDst_dests {ins : ssa.SsaInstr} {d : ssa.ValId} (h : constDst ins = some d) :
    d ∈ instrDests ins := by
  cases ins <;> simp_all [constDst, instrDests]

theorem rowDst_dests {ins : ssa.SsaInstr} {d : ssa.ValId} (h : rowDst ins = some d) :
    d ∈ instrDests ins := by
  cases ins with
  | ConstLiteral d' l => simp only [rowDst, Option.some.injEq] at h; subst h; simp [instrDests]
  | ConsHead d' l => simp only [rowDst, Option.some.injEq] at h; subst h; simp [instrDests]
  | ConsTail d' l => simp only [rowDst, Option.some.injEq] at h; subst h; simp [instrDests]
  | _ => exact constDst_dests (by simpa [rowDst] using h)

/-- **Every certificate row was checked**, at its block position. -/
theorem all_rows {atoms : List String} {fns : List ssa.SsaFunction} (fits : Fits fx prog g)
    (h : checkFunc fx atoms fns = true) {i : Nat} {r : RowC} (hr : fx.row i = some r) :
    ∃ b blk k, fx.f.blocks.val[b]? = some blk ∧ k ≤ blk.instrs.val.length ∧
      i = blockPc fx.f 0 b + k ∧ checkRow fx atoms fns b k i = true := by
  simp only [checkFunc, Bool.and_eq_true, decide_eq_true_eq] at h; replace h := h.1
  obtain ⟨⟨⟨⟨⟨-, hlen⟩, -⟩, -⟩, -⟩, hall⟩ := h
  have hi : i < fx.rows.length := lt_of_get?_some hr
  rw [hlen] at hi
  obtain ⟨b, blk, k, hb, hk, rfl⟩ := row_decomp fx.f hi
  exact ⟨b, blk, k, hb, hk, rfl, checked_at fits hall hb hk⟩

/-- **The fields of `FuncCert.WellFormed` that `check_func_cert` decides.** -/
theorem checkFunc_wf {atoms : List String} {fns : List ssa.SsaFunction} (fits : Fits fx prog g)
    (h : checkFunc fx atoms fns = true) :
    let fc := toFuncCert fx.f modAtom base entry fx.rows
    (∀ pc k, fc.opAt pc = some k → fc.RowAt pc) ∧
    (∀ pc k, fc.retOpAt pc ≠ some k) ∧
    (∀ pc ins, fc.InstrAt pc ins → ∀ id ∈ instrOperands ins, (fc.loc pc id).isSome) ∧
    (∀ pc term, fc.TermAt pc term → (fc.opAt pc).isSome →
      ∀ id ∈ termUses term, (fc.loc pc id).isSome) ∧
    (∀ pc ins, fc.InstrAt pc ins → ∀ id, id ∉ instrDests ins →
      (fc.loc (pc + 1) id).isSome → (fc.loc pc id).isSome) ∧
    (∀ pc term, fc.TermAt pc term → (fc.opAt pc).isSome →
      ∀ target args, (target, args) ∈ termEdges term → ∀ blk, fc.fn.blocks.val[target.val]? = some blk → ∀ id, id ∉ blk.params.val →
        (fc.loc (blockPc fc.fn fc.base target.val) id).isSome → (fc.loc pc id).isSome) ∧
    (∀ pc ins, fc.InstrAt pc ins → IsCall ins = false) ∧
    (∀ pc id l, fc.loc pc id = some l → LocOk fx.arch prog g l) ∧
    (∀ pc id l, fc.locAcross pc id ≠ some l) ∧
    (prog.frameSize g = 0 ∨ (prog.frameSize g + fx.arch.raPush) % 16 = 0) ∧
    (prog.frameSize g = 0 ∨
      (8 * ((prog.saved fx.arch g).length + (if fx.arch.lr.isSome then 1 else 0)) ≤ prog.frameSize g ∧
        prog.frameSize g < 2 ^ 31)) := by
  intro fc
  have hpar : fx.frame = 0 ∨ (fx.frame + fx.arch.raPush) % 16 = 0 := by
    simp only [checkFunc, Bool.and_eq_true, decide_eq_true_eq] at h; replace h := h.1
    exact h.1.1.1.2
  have hff : fx.frame = 0 ∨ (fx.save ≤ fx.frame ∧ fx.frame < 2 ^ 31) := by
    simp only [checkFunc, Bool.and_eq_true, decide_eq_true_eq] at h; replace h := h.1
    exact h.1.1.2
  -- an instruction or terminator at a block position: its row is checked
  have atInstr : ∀ pc ins, fc.InstrAt pc ins → ∃ b blk k, fx.f.blocks.val[b]? = some blk ∧
      blk.instrs.val[k]? = some ins ∧ pc = base + (blockPc fx.f 0 b + k) ∧
      checkRow fx atoms fns b k (blockPc fx.f 0 b + k) = true := by
    intro pc ins ⟨b, blk, k, hb, hins, hpc⟩
    have hk : k ≤ blk.instrs.val.length := Nat.le_of_lt (lt_of_get?_some hins)
    simp only [checkFunc, Bool.and_eq_true] at h; replace h := h.1
    refine ⟨b, blk, k, hb, hins, ?_, checked_at fits h.2 hb hk⟩
    rw [hpc]; show blockPc fx.f base b + k = _; rw [blockPc_add]; omega
  have atTerm : ∀ pc term, fc.TermAt pc term → ∃ b blk, fx.f.blocks.val[b]? = some blk ∧
      blk.term = term ∧ blk.instrs.val[blk.instrs.val.length]? = none ∧
      pc = base + (blockPc fx.f 0 b + blk.instrs.val.length) ∧
      checkRow fx atoms fns b blk.instrs.val.length (blockPc fx.f 0 b + blk.instrs.val.length) = true := by
    intro pc term ⟨b, blk, hb, ht, hpc⟩
    simp only [checkFunc, Bool.and_eq_true] at h; replace h := h.1
    refine ⟨b, blk, hb, ht, by simp, ?_, checked_at fits h.2 hb (le_refl _)⟩
    rw [hpc]; show blockPc fx.f base b + _ = _; rw [blockPc_add]; omega
  have noRet : ∀ pc k, fc.retOpAt pc ≠ some k := by
    intro pc k hk
    obtain ⟨i, r, -, hr, hx⟩ := row_of_bind (fx := fx) (base := base) hk
    obtain ⟨b, blk, k', -, -, -, hc⟩ := all_rows fits h hr
    obtain ⟨blk', r', -, hr', hret, -⟩ := checkRow_shape hc
    rw [hr] at hr'; cases hr'
    simp [opt, hret] at hx
  have boundary : ∀ i, (fc.opAt (base + i)).isSome → fx.opAtR i ≠ NONE := by
    intro i hi he
    rw [opAt_cert', he] at hi
    simp [opt] at hi
  have locRow : ∀ i id, (fc.loc (base + i) id) = fx.loc i id := fun i id => loc_cert
  refine ⟨?bnd, noRet, ?usesI, ?usesT, ?flowI, ?flowE, ?call, ?locs, ?across, ?par, ?ff⟩
  · intro pc k hk
    obtain ⟨i, r, rfl, hr, -⟩ := row_of_bind (fx := fx) (base := base) hk
    obtain ⟨b, blk, k', hb, hk', rfl, -⟩ := all_rows fits h hr
    have hpc : base + (blockPc fx.f 0 b + k') = blockPc fc.fn fc.base b + k' := by
      show _ = blockPc fx.f base b + k'; rw [blockPc_add fx.f base b]; omega
    cases hins : blk.instrs.val[k']? with
    | some ins => exact .inl ⟨ins, b, blk, k', hb, hins, hpc⟩
    | none =>
      have : k' = blk.instrs.val.length := by
        apply Nat.le_antisymm hk'
        apply Classical.byContradiction; intro hn
        rw [List.getElem?_eq_getElem (by omega)] at hins; cases hins
      subst this
      exact .inr ⟨blk.term, b, blk, hb, rfl, hpc⟩
  · intro pc ins hat id hid
    obtain ⟨b, blk, k, hb, hins, hpcI, hc⟩ := atInstr pc ins hat
    obtain ⟨-, hform⟩ := checkRow_instr hb hins hc
    rcases hform with ⟨c, rfl⟩ | ⟨d, l, rfl⟩ | ⟨d, l, hcons, hloc⟩ | ⟨d, args, rfl, hloc⟩ | hf
    · simp [instrOperands] at hid
    · simp [instrOperands] at hid
    · show ((toFuncCert fx.f modAtom base entry fx.rows).loc pc id).isSome
      rw [hpcI, loc_cert]
      rcases hcons with rfl | rfl <;> simp [instrOperands] at hid <;> (subst hid; exact hloc)
    · show ((toFuncCert fx.f modAtom base entry fx.rows).loc pc id).isSome
      rw [hpcI, loc_cert]
      exact hloc id (by simpa [instrOperands] using hid)
    · rcases silent_forms hf with ⟨n, rfl⟩ | ⟨d, n, rfl⟩ | ⟨d, a, rfl⟩ | ⟨d, rfl⟩ <;>
        simp [instrOperands] at hid
  · intro pc term hat ho id hid
    obtain ⟨b, blk, hb, rfl, hnone, rfl, hc⟩ := atTerm pc term hat
    obtain ⟨hu, hacc, -⟩ := checkRow_term hb hnone (boundary _ ho) hc
    rw [locRow]
    cases ht : blk.term with
    | Switch v kind cases d da =>
      rw [ht] at hu hid
      simp only [usesTermOk, allLocated, Bool.and_eq_true, List.all_eq_true] at hu
      simp only [termUses, List.mem_append, List.mem_cons, List.mem_flatMap] at hid
      obtain ⟨⟨hv, hda⟩, hcs⟩ := hu
      rcases hid with (rfl | ⟨c, hc', hid⟩) | hid
      · exact hv
      · exact hcs c hc' id hid
      · exact hda id hid
    | _ => rw [ht] at hu hacc hid; simp_all [termAccepted, usesTermOk, allLocated, termUses]
  · intro pc ins hat id hnd hnext
    obtain ⟨b, blk, k, hb, hins, rfl, hc⟩ := atInstr pc ins hat
    obtain ⟨⟨r2, hr2, hflow⟩, -⟩ := checkRow_instr hb hins hc
    rw [locRow]
    rw [show base + (blockPc fx.f 0 b + k) + 1 = base + (blockPc fx.f 0 b + k + 1) by omega,
      locRow] at hnext
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hnext
    simp only [Fx.loc, hr2] at hl
    obtain ⟨e, he, hid, -⟩ := findLoc_mem hl
    have hid' : e.id = id := UScalar.eq_of_val_eq hid
    subst hid'
    simp only [flowInstrOk, List.all_eq_true, Bool.or_eq_true] at hflow
    rcases hflow e he with hd | hs
    · split at hd
      · rename_i d hdst
        simp only [decide_eq_true_eq] at hd
        have : d = e.id := UScalar.eq_of_val_eq hd
        subst this
        exact absurd (rowDst_dests hdst) hnd
      · cases hd
    · exact hs
  · intro pc term hat ho target args hedge tblk htb id hnp hloc
    obtain ⟨b, blk, hb, rfl, hnone, rfl, hc⟩ := atTerm pc term hat
    obtain ⟨-, -, hedges⟩ := checkRow_term hb hnone (boundary _ ho) hc
    obtain ⟨tblk', tr0, tr, htb', htr0, htr, hflow⟩ := hedges _ _ hedge
    have : tblk' = tblk := by
      have := htb'.symm.trans htb; exact Option.some.inj this
    subst this
    have e0 : tr0 = blockPc fx.f 0 target.val := by
      have := fits.blockRow _ (lt_of_get?_some htb')
      rw [htr0] at this; exact Option.some.inj this
    rw [locRow]
    have hloc' : (fx.loc tr0 id).isSome := by
      rw [e0, ← locRow]
      have : blockPc fc.fn fc.base target.val = base + blockPc fx.f 0 target.val := blockPc_add _ _ _
      rw [← this]; exact hloc
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hloc'
    simp only [Fx.loc, htr] at hl
    obtain ⟨e, he, hid, -⟩ := findLoc_mem hl
    have hid' : e.id = id := UScalar.eq_of_val_eq hid
    subst hid'
    simp only [flowEdgeOk, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
      decide_eq_true_eq] at hflow
    rcases hflow e he with ⟨q, hq, hqv⟩ | hs
    · have : q = e.id := UScalar.eq_of_val_eq hqv
      subst this
      exact absurd hq hnp
    · exact hs
  · intro pc ins hat
    obtain ⟨b, blk, k, hb, hins, -, hc⟩ := atInstr pc ins hat
    obtain ⟨-, hform⟩ := checkRow_instr hb hins hc
    rcases hform with ⟨c, rfl⟩ | ⟨d, l, rfl⟩ | ⟨d, l, hcons, -⟩ | ⟨d, args, rfl, -⟩ | hf
    · rfl
    · rfl
    · rcases hcons with rfl | rfl <;> rfl
    · rfl
    · rcases silent_forms hf with ⟨n, rfl⟩ | ⟨d, n, rfl⟩ | ⟨d, a, rfl⟩ | ⟨d, rfl⟩ <;> rfl
  · intro pc id l hl
    obtain ⟨i, r, -, hr, hx⟩ := row_of_bind (fx := fx) (base := base) hl
    obtain ⟨b, blk, k', -, -, -, hc⟩ := all_rows fits h hr
    obtain ⟨blk', r', -, hr', -, -, hs, -⟩ := checkRow_shape hc
    rw [hr] at hr'; cases hr'
    obtain ⟨e, he, -, rfl⟩ := findLoc_mem hx
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    have := hs j (lt_of_get?_some hj)
    simp only [rowLocOk, hj, Bool.and_eq_true] at this
    exact locOk_of fits this.1
  · intro pc id l hl
    obtain ⟨i, r, -, hr, hx⟩ := row_of_bind (fx := fx) (base := base) hl
    obtain ⟨b, blk, k', -, -, -, hc⟩ := all_rows fits h hr
    obtain ⟨blk', r', -, hr', -, hs, -⟩ := checkRow_shape hc
    rw [hr] at hr'; cases hr'
    rw [hs] at hx
    simp [findLoc] at hx
  · rw [fits.frame]; exact hpar
  · have hs := fits.save
    unfold saveBytes at hs
    rw [fits.frame, hs]; exact hff

/-! ### The function: soundness -/

/-- **What `check_func_cert` does not check**: where the function sits in the SSA program and its
lowering (`FuncCert.WellFormed`'s placement fields; with `programExt p e = some code` they follow
from the module layout). -/
structure Placed (prog : Prog) (p : ssa.SsaProgram)
    (funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) (code : Program) (g : Nat) (fc : FuncCert) :
    Prop where
  member : fc.fn ∈ p.functions.val
  placed : ModuleFunctionAt p fc.fn fc.base
  modAtom : fc.modAtom = fc.fn.mod_atom.val ∧ prog.modAtom g = fc.modAtom
  loweredInstr : ∀ pc ins, fc.InstrAt pc ins → ∃ blk resume,
    (code.blocks fc.modAtom)[pc]? = some blk ∧
      instrExt (.ofProgram p) fc.fn fc.base fc.entry ins (programLink p funIndex) resume = some blk
  loweredTerm : ∀ pc term, fc.TermAt pc term → ∃ blk,
    (code.blocks fc.modAtom)[pc]? = some blk ∧
      termBlockExt fc.fn fc.base fc.entry term (programLink p funIndex) pc = some blk

/-- **Every row is a certified boundary, or a `Branch`'s** (`CERT-TERM-COVER`, lead 12-17 03:11):
`check_row` checks every row of every block, the terminator row (`blockPc + instrs.length`) included
(`check_block`'s `k ≤ n`), and rejects one with `op_at = NONE` (`rowShape`, Rust why 42) unless it is
the row of a `Branch` fused with the comparison before it (`branch_row`), whose row covers both. -/
theorem checkFunc_cover {atoms : List String} {fns : List ssa.SsaFunction} (fits : Fits fx prog g)
    (h : checkFunc fx atoms fns = true) :
    ∀ pc, (toFuncCert fx.f modAtom base entry fx.rows).RowAt pc →
      ((toFuncCert fx.f modAtom base entry fx.rows).opAt pc).isSome ∨
        ∃ c yes ys no ns, (toFuncCert fx.f modAtom base entry fx.rows).TermAt pc
          (.Branch c yes ys no ns) := by
  intro pc hrow
  have hall : (List.range fx.f.blocks.val.length).all (checkBlock fx atoms fns) = true := by
    simp only [checkFunc, Bool.and_eq_true] at h; exact h.1.2
  obtain ⟨b, blk, k, hb, hk, hpc⟩ : ∃ b blk k, fx.f.blocks.val[b]? = some blk ∧
      k ≤ blk.instrs.val.length ∧ pc = base + (blockPc fx.f 0 b + k) := by
    rcases hrow with ⟨ins, b, blk, k, hb, hins, hpc⟩ | ⟨term, b, blk, hb, -, hpc⟩
    · refine ⟨b, blk, k, hb, Nat.le_of_lt (lt_of_get?_some hins), ?_⟩
      rw [hpc]; show blockPc fx.f base b + k = _; rw [blockPc_add]; omega
    · refine ⟨b, blk, _, hb, le_refl _, ?_⟩
      rw [hpc]; show blockPc fx.f base b + _ = _; rw [blockPc_add]; omega
  have hc := checked_at fits hall hb hk
  obtain ⟨blk', r, hb', hr, -, -, -, hs⟩ := checkRow_shape hc
  rw [hb] at hb'; cases hb'
  subst hpc
  rcases hs with hs | ⟨-, rfl, hbr⟩
  · left
    simp only [Fx.row] at hr
    simp only [toFuncCert, Nat.le_add_right, if_true, Nat.add_sub_cancel_left, hr, Option.bind_some]
    simp [opt, hs]
  · right
    cases ht : blk.term with
    | Branch c yes ys no ns =>
      exact ⟨c, yes, ys, no, ns, b, blk, hb, ht, by
        show _ = blockPc fx.f base b + _; rw [blockPc_add fx.f base b]; omega⟩
    | _ => rw [ht] at hbr; cases hbr

/-- A `Branch`'s row has no boundary. -/
theorem checkFunc_bare {atoms : List String} {fns : List ssa.SsaFunction} (fits : Fits fx prog g)
    (h : checkFunc fx atoms fns = true) {b : Nat} {blk : ssa.SsaBlock}
    (hb : fx.f.blocks.val[b]? = some blk) (hbr : isBranch blk.term = true) :
    fx.opAtR (blockPc fx.f 0 b + blk.instrs.val.length) = NONE := by
  have hall : (List.range fx.f.blocks.val.length).all (checkBlock fx atoms fns) = true := by
    simp only [checkFunc, Bool.and_eq_true] at h; exact h.1.2
  have hc := checked_at fits hall hb (le_refl _)
  unfold checkRow at hc
  split at hc
  · rename_i blk' r hb' hr
    rw [hb] at hb'; cases hb'
    rw [if_pos ⟨rfl, hbr⟩] at hc
    simp only [branchRow, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [Fx.opAtR, hr]; exact hc.1.1.1.1
  · cases hc

/-- `opAt` at a row is its boundary. -/
theorem opAtR_of_opAt {i k : Nat}
    (h : (toFuncCert fx.f modAtom base entry fx.rows).opAt (base + i) = some k) :
    fx.opAtR i ≠ NONE := by
  intro he
  rw [opAt_cert', he] at h
  simp [opt] at h

/-- **`check_func_cert` is sound** (mirror layer): a function the mirror accepts has a well-formed
certificate, its entry template, and every certified boundary is an F0 row (`RowCert`) or the
local part of a tail call (`LocalTail`), with the certificate's rank. -/
theorem checkFunc_sound {W : Type}
    {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {atoms : List String} {fns : List ssa.SsaFunction} {p : ssa.SsaProgram} {code : Program}
    (fits : Fits fx prog g) (pf : ProgFits atoms prog thunkOf unpack) (ff : FuncsFit fns thunkOf)
    (hexp : ∀ m f n, F0Builtin (prog.atomName m) (prog.atomName f) n → code.exports m f n = .builtin)
    (hentry : (fx.f.blocks.val[0]?).map (fun b => b.params.val) = some entry)
    (placed : Placed prog p funIndex code g (toFuncCert fx.f modAtom base entry fx.rows))
    (h : checkFunc fx atoms fns = true) :
    (toFuncCert fx.f modAtom base entry fx.rows).WellFormed fx.arch prog p funIndex code g ∧
      EntryCert fx.arch abiReal prog (abiTable (W := W) fx.arch thunkOf unpack exportOf) g
        (toFuncCert fx.f modAtom base entry fx.rows) ∧
      ∀ pc k, (toFuncCert fx.f modAtom base entry fx.rows).opAt pc = some k →
        RowCert fx.arch abiReal prog (abiTable (W := W) fx.arch thunkOf unpack exportOf) unpack code g
            (toFuncCert fx.f modAtom base entry fx.rows) (rankFn fx base) pc ∨
          LocalTail fx fns prog (abiTable (W := W) fx.arch thunkOf unpack exportOf) g
            (toFuncCert fx.f modAtom base entry fx.rows) pc ∨
          LitRowShape fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows) pc ∨
          ConsRowCert fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows) pc ∨
          SwitchRowCert fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows) pc ∨
          CmpRowCert fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows) pc := by
  obtain ⟨bnd, noRet, usesI, usesT, flowI, flowE, noCall, locs, noAcross, par, -⟩ :=
    checkFunc_wf (modAtom := modAtom) (base := base) (entry := entry) fits h
  have hent : entryCert fx = true := by
    simp only [checkFunc, Bool.and_eq_true] at h; replace h := h.1; exact h.1.2
  refine ⟨⟨placed.member, placed.placed, placed.modAtom, ?_, placed.loweredInstr, placed.loweredTerm,
      bnd, (fun pc k hk => absurd hk (noRet pc k)), usesI, usesT, flowI, flowE,
      (fun pc ins hat hc => absurd hc (by rw [noCall pc ins hat]; decide)),
      (fun pc id l k _ _ hk => absurd hk (noRet pc k)), locs,
      (fun pc id l hl => absurd hl (noAcross pc id l)), par,
      (fun _ hx => by obtain ⟨pc, k, hk⟩ := hx; exact absurd hk (noRet pc k))⟩,
    entryCert_of fits hentry hent, ?_⟩
  · cases hb : fx.f.blocks.val[0]? with
    | none => rw [hb] at hentry; cases hentry
    | some blk =>
      rw [hb] at hentry
      exact ⟨blk, by rw [List.head?_eq_getElem?]; exact hb, Option.some.inj hentry⟩
  · intro pc k hk
    obtain ⟨i, r, rfl, hr, -⟩ := row_of_bind (fx := fx) (base := base) hk
    obtain ⟨b, blk, k', hb, hk', rfl, hc⟩ := all_rows fits h hr
    have := checkRow_sound (W := W) (thunkOf := thunkOf) (exportOf := exportOf) (modAtom := modAtom)
      (base := base) (entry := entry) fits pf ff hexp hb hk' (opAtR_of_opAt hk)
      (fun hbr => checkFunc_bare fits h hb hbr) hc
    rwa [blockPc_add fx.f base b, Nat.add_assoc] at this

/-- **`check_func_cert` is sound, without placement** (mirror layer): every certified boundary is
an F0 row or the local part of a tail call, with the certificate's rank, and the entry template is
certified. With `checkFunc_wf` (the decidable `FuncCert.WellFormed` fields and `FrameFits` at `g`),
this is what the hop's premises take from one function's check. -/
theorem checkFunc_sound_local {W : Type} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {atoms : List String} {fns : List ssa.SsaFunction} {code : Program}
    (fits : Fits fx prog g) (pf : ProgFits atoms prog thunkOf unpack) (ff : FuncsFit fns thunkOf)
    (hexp : ∀ m f n, F0Builtin (prog.atomName m) (prog.atomName f) n → code.exports m f n = .builtin)
    (hentry : (fx.f.blocks.val[0]?).map (fun b => b.params.val) = some entry)
    (h : checkFunc fx atoms fns = true) :
    (∀ pc k, (toFuncCert fx.f modAtom base entry fx.rows).opAt pc = some k →
        RowCert fx.arch abiReal prog (abiTable (W := W) fx.arch thunkOf unpack exportOf) unpack code g
            (toFuncCert fx.f modAtom base entry fx.rows) (rankFn fx base) pc ∨
          LocalTail fx fns prog (abiTable (W := W) fx.arch thunkOf unpack exportOf) g
            (toFuncCert fx.f modAtom base entry fx.rows) pc ∨
          LitRowShape fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows) pc ∨
          ConsRowCert fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows) pc ∨
          SwitchRowCert fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows) pc ∨
          CmpRowCert fx.arch abiReal prog g (toFuncCert fx.f modAtom base entry fx.rows) pc) ∧
      EntryCert fx.arch abiReal prog (abiTable (W := W) fx.arch thunkOf unpack exportOf) g
        (toFuncCert fx.f modAtom base entry fx.rows) := by
  have hent : entryCert fx = true := by
    simp only [checkFunc, Bool.and_eq_true] at h; replace h := h.1; exact h.1.2
  refine ⟨fun pc k hk => ?_, entryCert_of fits hentry hent⟩
  obtain ⟨i, r, rfl, hr, -⟩ := row_of_bind (fx := fx) (base := base) hk
  obtain ⟨b, blk, k', hb, hk', rfl, hc⟩ := all_rows fits h hr
  have := checkRow_sound (W := W) (thunkOf := thunkOf) (exportOf := exportOf) (modAtom := modAtom)
    (base := base) (entry := entry) fits pf ff hexp hb hk' (opAtR_of_opAt hk)
      (fun hbr => checkFunc_bare fits h hb hbr) hc
  rwa [blockPc_add fx.f base b, Nat.add_assoc] at this

end

end BeamcProofs.Sim.F0.CertCheck

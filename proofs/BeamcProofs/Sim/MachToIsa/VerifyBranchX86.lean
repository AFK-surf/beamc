/-
Workflow E (Front B, c + d): local branches on x86-64. When `verify_encoded_layout` accepts, every
`Jmp` / `Jcc` step decodes (`X86BranchDecode`, `rel8` or `rel32`) and its target is the address
`finish_walk_sites` holds for the branch's label (`check_branches`).

The assembly at `encAddr` (`local_jmp`, `local_jcc`) is in `VerifyBranchLayoutX86`.
-/
import BeamcProofs.Sim.MachToIsa.VerifyStepAddr
import BeamcProofs.Sim.MachToIsa.X86Forward
import BeamcProofs.Sim.MachToIsa.VerifyEnvPrim

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyBranchX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err)

/-! ## c: `check_x86_branch` read back -/

/-- The condition and label of a local branch op (`none` for every other op). -/
def condLabel : mach.MachOp → Option (Option mach.Cond × Std.U32)
  | .Jmp l => some (none, l)
  | .Jcc c l => some (some c, l)
  | _ => none

/-- The displacement bytes `dbs` of a branch encode `disp`: one byte (`rel8`, sign-extended) or
four little-endian bytes (`rel32`). -/
def BranchDisp (dbs : List Std.U8) (disp : BitVec 32) : Prop :=
  (∃ a, dbs = [a] ∧ disp = a.bv.signExtend 32) ∨
  (∃ a b c d, dbs = [a, b, c, d] ∧ disp = le32val a.bv b.bv c.bv d.bv)

theorem x86_decode_rel32 (cc : Option mach.Cond) (a b c d : BitVec 8) :
    decodeX86 (x86BranchOpcode cc ++ [a, b, c, d]) =
      some ⟨0, false, x86BranchOpcode cc, 0, none, [a, b, c, d]⟩ := by
  cases cc with
  | none => simp (config := {decide := true}) [x86BranchOpcode, decodeX86, kind]
  | some c =>
    cases c <;> simp (config := {decide := true}) [x86BranchOpcode, condX86, decodeX86, kind]

theorem x86_decode_rel8 (cc : Option mach.Cond) (a : BitVec 8) :
    decodeX86 (x86Branch8Opcode cc ++ [a]) = some ⟨0, false, x86Branch8Opcode cc, 0, none, [a]⟩ :=
  x86_decode_branch8 cc a

theorem bytesAt_take (t : List Std.U8) (p n : Nat) (h : p + n ≤ t.length) :
    X86BytesAt t p ((t.drop p).take n) :=
  ⟨t.take p, t.drop (p + n), by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop],
    by simp; omega⟩

theorem getElem?_take_drop {t : List Std.U8} {p n q : Nat} (hq : q < n) :
    ((t.drop p).take n)[q]? = t[p + q]? := by
  rw [List.getElem?_take, if_pos hq, List.getElem?_drop]


theorem take_drop_append {t : List Std.U8} {p : Nat} {opc : List Std.U8} (n : Nat)
    (hfit : p + opc.length + n ≤ t.length) (hpre : ∀ q < opc.length, t[p + q]? = opc[q]?) :
    opc ++ (t.drop (p + opc.length)).take n = (t.drop p).take (opc.length + n) := by
  apply List.ext_getElem?
  intro q
  by_cases hq : q < opc.length
  · rw [List.getElem?_append_left hq, getElem?_take_drop (by omega), hpre q hq]
  · rw [List.getElem?_append_right (by omega)]
    by_cases hq2 : q < opc.length + n
    · rw [getElem?_take_drop (by omega), getElem?_take_drop hq2]
      congr 1; omega
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- A `rel32` branch whose opcode bytes `opc` sit at `p`. -/
theorem fin_rel32 {t : List Std.U8} {p : Nat} {cc : Option mach.Cond} {opc : List Std.U8}
    (hopc : opc.map (·.bv) = x86BranchOpcode cc) (hfit : p + opc.length + 4 ≤ t.length)
    (hpre : ∀ q < opc.length, t[p + q]? = opc[q]?) :
    ∃ dbs disp, X86BytesAt t p (opc ++ dbs) ∧ X86BranchDecode cc ((opc ++ dbs).map (·.bv)) disp ∧
      dbs.length = 4 ∧ BranchDisp dbs disp := by
  have hl : ((t.drop (p + opc.length)).take 4).length = 4 := by simp; omega
  refine ⟨(t.drop (p + opc.length)).take 4, ?_⟩
  rw [take_drop_append 4 hfit hpre]
  generalize hd : (t.drop (p + opc.length)).take 4 = dbs at hl
  rcases dbs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _⟩⟩⟩⟩⟩ <;> simp at hl
  refine ⟨le32val a.bv b.bv c.bv d.bv, bytesAt_take t p _ (by omega), ?_, rfl,
    Or.inr ⟨a, b, c, d, rfl, rfl⟩⟩
  rw [← take_drop_append 4 hfit hpre, hd, List.map_append, hopc]
  exact X86BranchDecode.rel32 (x86_decode_rel32 cc a.bv b.bv c.bv d.bv)

/-- A `rel8` branch whose opcode bytes `opc` sit at `p`. -/
theorem fin_rel8 {t : List Std.U8} {p : Nat} {cc : Option mach.Cond} {opc : List Std.U8}
    (hopc : opc.map (·.bv) = x86Branch8Opcode cc) (hfit : p + opc.length + 1 ≤ t.length)
    (hpre : ∀ q < opc.length, t[p + q]? = opc[q]?) :
    ∃ dbs disp, X86BytesAt t p (opc ++ dbs) ∧ X86BranchDecode cc ((opc ++ dbs).map (·.bv)) disp ∧
      dbs.length = 1 ∧ BranchDisp dbs disp := by
  have hl : ((t.drop (p + opc.length)).take 1).length = 1 := by simp; omega
  refine ⟨(t.drop (p + opc.length)).take 1, ?_⟩
  rw [take_drop_append 1 hfit hpre]
  generalize hd : (t.drop (p + opc.length)).take 1 = dbs at hl
  rcases dbs with _ | ⟨a, _ | ⟨b, _⟩⟩ <;> simp at hl
  refine ⟨a.bv.signExtend 32, bytesAt_take t p _ (by omega), ?_, rfl, Or.inl ⟨a, rfl, rfl⟩⟩
  rw [← take_drop_append 1 hfit hpre, hd, List.map_append, hopc]
  exact X86BranchDecode.rel8 (x86_decode_rel8 cc a.bv)

theorem u32_usize_val (a : Std.U32) : (UScalar.cast .Usize a).val = a.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

theorem lift_u32_usize {a : Std.U32} {b : Std.Usize} (h : lift (UScalar.cast .Usize a) = ok b) :
    b.val = a.val := by
  simp only [lift] at h; rw [← Result.ok_injective h]; exact u32_usize_val a

/-- `cover` touches only the coverage: the pending checks stay. -/
theorem cover_pend {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {s l : Std.U32} {v : Std.U8}
    {b : Bool} (h : encode.verify.cover prog out prims w s l v = ok (b, w')) : w'.pend = w.pend := by
  unfold encode.verify.cover at h
  iterate 4 obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h; rfl

/-- What `check_x86_branch` read at `pc`: the op is a local branch, the bytes `opc ++ dbs` at `pc`
decode to it with displacement `disp`, `len` is their length, and the walk appended the displacement
field `(field, label, fi, width)` to `pend.branches` (`pre` before, `post` after). -/
def BranchRead (text : List Std.U8) (pc : Nat) (op : mach.MachOp) (len : Nat) (fi : Std.Usize)
    (pre post : List (Std.U32 × Std.U32 × Std.U32 × Std.U8)) : Prop :=
  ∃ (cc : Option mach.Cond) (l : Std.U32) (opc dbs : List Std.U8) (disp : BitVec 32)
    (field width : Std.U32),
    condLabel op = some (cc, l) ∧ X86BytesAt text pc (opc ++ dbs) ∧
    X86BranchDecode cc ((opc ++ dbs).map (·.bv)) disp ∧ len = (opc ++ dbs).length ∧
    field.val = pc + opc.length ∧ width.val = dbs.length ∧ BranchDisp dbs disp ∧
    post = pre ++ [(field, l, UScalar.cast .U32 fi, UScalar.cast .U8 width)]

theorem close_rel8 {text : List Std.U8} {pc : Nat} {op : mach.MachOp} {cc : Option mach.Cond}
    {l : Std.U32} {b0 : Std.U8} {len : Nat} {fi : Std.Usize}
    {pre post : List (Std.U32 × Std.U32 × Std.U32 × Std.U8)} {field width : Std.U32}
    (hcl : condLabel op = some (cc, l)) (hopc : [b0.bv] = x86Branch8Opcode cc)
    (hb0 : text[pc]? = some b0) (hfit : pc + 2 ≤ text.length) (hlen : len = 2)
    (hf : field.val = pc + 1) (hw : width.val = 1)
    (hpost : post = pre ++ [(field, l, UScalar.cast .U32 fi, UScalar.cast .U8 width)]) :
    BranchRead text pc op len fi pre post := by
  obtain ⟨dbs, disp, hb, hd, hl, hbd⟩ := fin_rel8 (opc := [b0]) (t := text) (p := pc) (cc := cc)
    (by simpa using hopc) (by simp; omega)
    (by intro q hq; simp at hq; subst hq; simpa using hb0)
  exact ⟨cc, l, [b0], dbs, disp, field, width, hcl, hb, hd, by simp [hl, hlen],
    by simpa using hf, by rw [hw, hl], hbd, hpost⟩

theorem close_rel32a {text : List Std.U8} {pc : Nat} {op : mach.MachOp} {cc : Option mach.Cond}
    {l : Std.U32} {b0 : Std.U8} {len : Nat} {fi : Std.Usize}
    {pre post : List (Std.U32 × Std.U32 × Std.U32 × Std.U8)} {field width : Std.U32}
    (hcl : condLabel op = some (cc, l)) (hopc : [b0.bv] = x86BranchOpcode cc)
    (hb0 : text[pc]? = some b0) (hfit : pc + 5 ≤ text.length) (hlen : len = 5)
    (hf : field.val = pc + 1) (hw : width.val = 4)
    (hpost : post = pre ++ [(field, l, UScalar.cast .U32 fi, UScalar.cast .U8 width)]) :
    BranchRead text pc op len fi pre post := by
  obtain ⟨dbs, disp, hb, hd, hl, hbd⟩ := fin_rel32 (opc := [b0]) (t := text) (p := pc) (cc := cc)
    (by simpa using hopc) (by simp; omega)
    (by intro q hq; simp at hq; subst hq; simpa using hb0)
  exact ⟨cc, l, [b0], dbs, disp, field, width, hcl, hb, hd, by simp [hl, hlen],
    by simpa using hf, by rw [hw, hl], hbd, hpost⟩

theorem close_rel32b {text : List Std.U8} {pc : Nat} {op : mach.MachOp} {cc : Option mach.Cond}
    {l : Std.U32} {b0 b1 : Std.U8} {len : Nat} {fi : Std.Usize}
    {pre post : List (Std.U32 × Std.U32 × Std.U32 × Std.U8)} {field width : Std.U32}
    (hcl : condLabel op = some (cc, l)) (hopc : [b0.bv, b1.bv] = x86BranchOpcode cc)
    (hb0 : text[pc]? = some b0) (hb1 : text[pc + 1]? = some b1) (hfit : pc + 6 ≤ text.length)
    (hlen : len = 6) (hf : field.val = pc + 2) (hw : width.val = 4)
    (hpost : post = pre ++ [(field, l, UScalar.cast .U32 fi, UScalar.cast .U8 width)]) :
    BranchRead text pc op len fi pre post := by
  obtain ⟨dbs, disp, hb, hd, hl, hbd⟩ := fin_rel32 (opc := [b0, b1]) (t := text) (p := pc)
    (cc := cc) (by simpa using hopc) (by simp; omega)
    (by
      intro q hq; simp at hq
      rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
      · simpa using hb0
      · simpa using hb1)
  exact ⟨cc, l, [b0, b1], dbs, disp, field, width, hcl, hb, hd, by simp [hl, hlen],
    by simpa using hf, by rw [hw, hl], hbd, hpost⟩

set_option hygiene false in
/-- `h` takes the `else` branch of `if c`: its `then` branch is an error (`verr` then `Err`). -/
macro "vbx_esplit" hc:ident c:term : tactic => `(tactic| (
  try dsimp only at h
  by_cases $hc : $c
  · rw [if_pos $hc] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases congrArg Prod.fst (Result.ok_injective h)
  rw [if_neg $hc] at h))

/-- **c: an accepted `check_x86_branch`** at `pc` read back (`BranchRead`). -/
theorem check_x86_branch_ok {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc : Std.U32} {op : mach.MachOp} {len : Std.U32}
    (h : encode.verify.check_x86_branch prog out prims w fi pc op = ok (.Ok len, w')) :
    BranchRead out.text.val pc.val op len.val fi w.pend.branches.val w'.pend.branches.val := by
  have hmax := usize_max_ge
  unfold encode.verify.check_x86_branch at h
  obtain ⟨a, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  have hav : a.val = pc.val := lift_u32_usize ha
  vbx_esplit hin (a >= alloc.vec.Vec.len out.text)
  have hin' : pc.val < out.text.val.length := by
    have : ¬ (alloc.vec.Vec.len out.text).val ≤ a.val := fun q => hin q
    simp at this; omega
  obtain ⟨⟨label, isj, cc⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b0, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hb0lt, hb0'⟩ := vidx_ok _ _ _ hb0
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hi1v := uadd_val hi1
  simp at hi1v
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨len0, field, width⟩, htri, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if len0 = 0#u32 then _ else _) = _ at h
  vbx_esplit hlen0 (len0 = 0#u32)
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  have hi3v : i3.val = len0.val := lift_u32_usize hi3
  have hi4v := uadd_val hi4
  vbx_esplit hfit (i4 > alloc.vec.Vec.len out.text)
  have hfit' : pc.val + len0.val ≤ out.text.val.length := by
    have : ¬ (alloc.vec.Vec.len out.text).val < i4.val := fun q => hfit q
    simp at this; omega
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨u1, w1⟩, hc1, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨u2, w2⟩, hc2, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨w3, hw3, h⟩ := (bind_eq_ok _ _ _).mp h
  have hp3 : w3.pend = w.pend := by
    rw [← cover_pend hc1, ← cover_pend hc2]
    split at hw3
    · iterate 3 obtain ⟨_, _, hw3⟩ := (bind_eq_ok _ _ _).mp hw3
      cases Result.ok_injective hw3; rfl
    · cases Result.ok_injective hw3; rfl
  obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  have h := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hpend : v.val = w.pend.branches.val ++ [(field, label, UScalar.cast .U32 fi, UScalar.cast .U8 width)] := by
    rw [VerifyX86.vpush_ok hv, hp3]
    simp only [lift] at hi7 hi8
    rw [← Result.ok_injective hi7, ← Result.ok_injective hi8]
  -- the text bytes
  have tb : ∀ q, q < len0.val → out.text.val[pc.val + q]? = ((out.text.val.drop pc.val).take len0.val)[q]? :=
    fun q hq => (getElem?_take_drop hq).symm
  have hb0v : out.text.val[pc.val]? = some b0 := by
    rw [hb0', ← hav]; exact List.getElem?_eq_getElem _
  have hb1v : pc.val + 1 < out.text.val.length → out.text.val[pc.val + 1]? = some b1 := by
    intro hlt
    split at hb1
    · obtain ⟨_, hb1'⟩ := vidx_ok _ _ _ hb1
      rw [show pc.val + 1 = i1.val by omega, hb1']; exact List.getElem?_eq_getElem _
    · rename_i hn; exfalso; apply hn
      show i1.val < out.text.val.length
      omega
  have hpost : (({ w3 with pend := { w3.pend with branches := v } } : encode.verify.Walk)).pend.branches.val =
      w.pend.branches.val ++ [(field, label, UScalar.cast .U32 fi, UScalar.cast .U8 width)] := hpend
  clear tb
  cases op
  case Jmp l =>
    have e := Result.ok_injective hop
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rw [if_neg (by decide)] at htri
    simp only [Bool.false_eq_true, ↓reduceIte] at htri
    split at htri
    · rename_i hb
      obtain ⟨i, hi, htri⟩ := (bind_eq_ok _ _ _).mp htri
      have hiv := uadd_val hi
      cases Result.ok_injective htri
      simp at hfit' hiv
      exact close_rel32a rfl (by rw [hb]; rfl) hb0v (by omega) (by simp) (by omega) (by simp) hpost
    · split at htri
      · rename_i _ hb
        obtain ⟨i, hi, htri⟩ := (bind_eq_ok _ _ _).mp htri
        have hiv := uadd_val hi
        cases Result.ok_injective htri
        simp at hfit' hiv
        exact close_rel8 rfl (by rw [hb]; rfl) hb0v (by omega) (by simp) (by omega) (by simp) hpost
      · cases Result.ok_injective htri; exact absurd rfl hlen0
  case Jcc =>
    obtain ⟨ci, hci, hop⟩ := (bind_eq_ok _ _ _).mp hop
    rw [x86_cond_code_spec] at hci
    cases Result.ok_injective hci
    have e := Result.ok_injective hop
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have hc255 : ∀ c : mach.Cond, ¬ ((⟨condX86 c⟩ : Std.U8) = 255#u8) := by
      intro c; cases c <;> decide
    rw [if_neg (hc255 _)] at htri
    simp only [↓reduceIte, lift, bind_ok] at htri
    split at htri
    · rename_i hb
      split at htri
      · rename_i hb1
        obtain ⟨i, hi, htri⟩ := (bind_eq_ok _ _ _).mp htri
        have hiv := uadd_val hi
        cases Result.ok_injective htri
        simp at hfit' hiv
        exact close_rel32b rfl (by rw [hb, hb1]; simp [x86BranchOpcode] <;> rfl) hb0v
          (hb1v (by omega)) (by omega) (by simp) (by omega) (by simp) hpost
      · split at htri
        · rename_i _ hb'
          obtain ⟨i, hi, htri⟩ := (bind_eq_ok _ _ _).mp htri
          have hiv := uadd_val hi
          cases Result.ok_injective htri
          simp at hfit' hiv
          exact close_rel8 rfl (by rw [hb']; simp [x86Branch8Opcode] <;> rfl) hb0v (by omega)
            (by simp) (by omega) (by simp) hpost
        · cases Result.ok_injective htri; exact absurd rfl hlen0
    · split at htri
      · rename_i _ hb'
        obtain ⟨i, hi, htri⟩ := (bind_eq_ok _ _ _).mp htri
        have hiv := uadd_val hi
        cases Result.ok_injective htri
        simp at hfit' hiv
        exact close_rel8 rfl (by rw [hb']; simp [x86Branch8Opcode] <;> rfl) hb0v (by omega)
          (by simp) (by omega) (by simp) hpost
      · cases Result.ok_injective htri; exact absurd rfl hlen0
  all_goals
    have e := Result.ok_injective hop
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rw [if_pos rfl] at htri
    cases Result.ok_injective htri
    exact absurd rfl hlen0

/-! ## d: `check_branches` -/

theorem itryMk_val {ty} {x : Int} {y : IScalar ty} (h : IScalar.tryMk ty x = ok y) : y.val = x := by
  have e := IScalar.tryMk_eq ty x
  rw [h] at e
  exact e.1

theorem i64_of_u32 {x : Std.U32} {y : Std.I64} (h : I64.Insts.CoreConvertFromU32.from x = ok y) :
    y.val = x.val :=
  itryMk_val h

theorem iadd_val {ty} {x y z : IScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have e := IScalar.add_equiv x y
  rw [h] at e
  exact e.2.1

/-- What `check_branches` checked of a recorded branch field `(field, label, f, width)`: the label
is bound to `t ≠ u32::MAX`, and the displacement there reaches `t` (x86-64 widths). -/
def BranchHit (prog : mach.PhysMachProgram) (out : encode.CompiledProgram) (labels : List Std.U32)
    (label_bases : List Std.Usize) (e : Std.U32 × Std.U32 × Std.U32 × Std.U8) : Prop :=
  ∃ fn b t, prog.functions.val[e.2.2.1.val]? = some fn ∧ e.2.1.val < fn.num_labels.val ∧
    label_bases[e.2.2.1.val]? = some b ∧ labels[b.val + e.2.1.val]? = some t ∧
    t ≠ core.num.U32.MAX ∧
    (e.2.2.2.val = 1 → ∃ a, out.text.val[e.1.val]? = some a ∧
      (e.1.val : Int) + 1 + a.bv.toInt = t.val) ∧
    (e.2.2.2.val ≠ 1 → e.2.2.2.val ≤ 4 →
      encode.verify.x86_target (alloc.vec.Vec.deref out.text) e.1 = ok (some t))

/-- **`check_branches`' loop** accepts only if every recorded branch field from `k` on hits its
label. -/
theorem check_branches_loop_ok (prog : mach.PhysMachProgram) (w : encode.verify.Walk)
    (labels : Slice Std.U32) (label_bases : Slice Std.Usize) :
    ∀ n (out : encode.CompiledProgram) (ok1 : Bool) (k : Std.Usize),
      w.pend.branches.val.length - k.val = n →
      encode.verify.check_branches_loop prog out w labels label_bases ok1 k = ok true →
      ok1 = true ∧ ∀ q e, k.val ≤ q → w.pend.branches.val[q]? = some e →
        BranchHit prog out labels.val label_bases.val e := by
  intro n
  induction n with
  | zero =>
    intro out ok1 k hn h
    have hge : ¬ (k < alloc.vec.Vec.len w.pend.branches) := by
      intro hc; have : k.val < w.pend.branches.val.length := hc; omega
    unfold encode.verify.check_branches_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.check_branches_loop.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    refine ⟨Result.ok_injective h, fun q e hq he => ?_⟩
    have := (List.getElem?_eq_some_iff.mp he).1
    omega
  | succ n ih =>
    intro out ok1 k hn h
    have hlt : k < alloc.vec.Vec.len w.pend.branches := by
      show k.val < w.pend.branches.val.length; omega
    have hmax := usize_max_ge
    unfold encode.verify.check_branches_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, hl⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.check_branches_loop.body, hlt, ite_true] at hb
    obtain ⟨⟨field, label, f, width⟩, he, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨hk, he'⟩ := vidx_ok _ _ _ he
    obtain ⟨i1, hi1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨pmf, hpmf, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨fl, hfl, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨t, ht, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨out1, got⟩, hg, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨ok2, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases Result.ok_injective hb
    dsimp only at hl
    clear h
    have hout : out1 = out := by
      split at hg
      · obtain ⟨_, _, hg⟩ := (bind_eq_ok _ _ _).mp hg
        exact (congrArg Prod.fst (Result.ok_injective hg)).symm
      · obtain ⟨_, _, hg⟩ := (bind_eq_ok _ _ _).mp hg
        exact (congrArg Prod.fst (Result.ok_injective hg)).symm
    subst hout
    have hk1v := uadd_val hk1
    obtain ⟨hok, hrest⟩ := ih out1 ok2 k1 (by simp at hk1v; omega)
      (by unfold encode.verify.check_branches_loop; dsimp only; exact hl)
    subst hok
    -- `ok2 = true`: every check passed
    have hmx : t ≠ core.num.U32.MAX ∧ ok1 = true ∧
        ∃ t64, I64.Insts.CoreConvertFromU32.from t = ok t64 ∧ got = t64 := by
      split at hok2
      · cases Result.ok_injective hok2
      · rename_i hnt
        obtain ⟨i3, hi3, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
        split at hok2
        · cases Result.ok_injective hok2
        · rename_i hne
          obtain ⟨o, _, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          split at hok2
          · cases Result.ok_injective hok2
          · refine ⟨hnt, Result.ok_injective hok2, i3, hi3, ?_⟩
            exact Decidable.byContradiction fun hc => hne (bne_iff_ne.mpr hc)
    obtain ⟨hnt, rfl, t64, ht64, rfl⟩ := hmx
    have ht64v := i64_of_u32 ht64
    refine ⟨rfl, fun q e hq he => ?_⟩
    rcases Nat.lt_or_ge k.val q with hq' | hq'
    · exact hrest q e (by simp at hk1v; omega) he
    have hqk : q = k.val := by omega
    subst hqk
    rw [List.getElem?_eq_getElem hk] at he
    cases Option.some.inj he
    rw [← he']
    have hi1v := lift_u32_usize hi1
    obtain ⟨_, hpmf'⟩ := vidx_ok _ _ _ hpmf
    have hflv := lift_u32_usize hfl
    have hi2v := lift_u32_usize hi2
    split at ht
    · rename_i hlab
      obtain ⟨i3, hi3, ht⟩ := (bind_eq_ok _ _ _).mp ht
      obtain ⟨i4, hi4, ht⟩ := (bind_eq_ok _ _ _).mp ht
      obtain ⟨i5, hi5, ht⟩ := (bind_eq_ok _ _ _).mp ht
      obtain ⟨i6, hi6, ht⟩ := (bind_eq_ok _ _ _).mp ht
      have hi3v := lift_u32_usize hi3
      have hi5v := lift_u32_usize hi5
      have hi6v := uadd_val hi6
      obtain ⟨_, hi4'⟩ := sidx_ok _ _ _ hi4
      obtain ⟨_, ht'⟩ := sidx_ok _ _ _ ht
      refine ⟨pmf, i4, t, ?_, ?_, ?_, ?_, hnt, ?_, ?_⟩
      · rw [hpmf', ← hi1v]; exact List.getElem?_eq_getElem _
      · have : i2.val < fl.val := hlab
        dsimp only; omega
      · rw [hi4', ← hi3v]; exact List.getElem?_eq_getElem _
      · have e6 : i4.val + label.val = i6.val := by rw [hi6v, hi5v]
        dsimp only
        rw [e6, ht']; exact List.getElem?_eq_getElem _
      · intro hw1
        have hw1' : width = 1#u8 := by
          apply UScalar.eq_of_val_eq; simpa using hw1
        have hw4 : ¬ width > 4#u8 := by
          rw [hw1']; decide
        rw [if_neg hw4] at hg
        obtain ⟨i3', hi3', hg⟩ := (bind_eq_ok _ _ _).mp hg
        cases Result.ok_injective hg
        rw [if_pos hw1'] at hi3'
        obtain ⟨j4, hj4, hi3'⟩ := (bind_eq_ok _ _ _).mp hi3'
        obtain ⟨j5, hj5, hi3'⟩ := (bind_eq_ok _ _ _).mp hi3'
        obtain ⟨j6, hj6, hi3'⟩ := (bind_eq_ok _ _ _).mp hi3'
        obtain ⟨j7, hj7, hi3'⟩ := (bind_eq_ok _ _ _).mp hi3'
        obtain ⟨j8, hj8, hi3'⟩ := (bind_eq_ok _ _ _).mp hi3'
        obtain ⟨j9, hj9, hi3'⟩ := (bind_eq_ok _ _ _).mp hi3'
        have hj4v := i64_of_u32 hj4
        have hj5v := iadd_val hj5
        have hj6v := lift_u32_usize hj6
        obtain ⟨_, hj7'⟩ := vidx_ok _ _ _ hj7
        have hj8v : j8.val = j7.bv.toInt := by
          simp only [lift] at hj8; rw [← Result.ok_injective hj8]
          simp only [IScalar.val, UScalar.hcast_bv_eq]; rfl
        have hj9v : j9.val = j8.val := by
          simp only [lift] at hj9; rw [← Result.ok_injective hj9]
          exact core.convert.num.FromI64I8.from_val_eq j8
        have hsum := iadd_val hi3'
        refine ⟨j7, ?_, ?_⟩
        · rw [hj7', ← hj6v]; exact List.getElem?_eq_getElem _
        · dsimp only
          rw [← ht64v, hsum, hj9v, hj8v, hj5v, hj4v]
          first | rfl | simp
      · intro hw1 hw4
        dsimp only at hw1 hw4
        have hw1' : ¬ width = 1#u8 := fun e => hw1 (by rw [e]; rfl)
        have hw4' : ¬ width > 4#u8 := by
          intro c; have : (4 : Nat) < width.val := c; omega
        rw [if_neg hw4'] at hg
        obtain ⟨i3', hi3', hg⟩ := (bind_eq_ok _ _ _).mp hg
        cases Result.ok_injective hg
        rw [if_neg hw1'] at hi3'
        obtain ⟨o, ho, hi3'⟩ := (bind_eq_ok _ _ _).mp hi3'
        cases o with
        | none =>
          exfalso
          have := Result.ok_injective hi3'
          have hv := congrArg IScalar.val this
          rw [ht64v] at hv
          simp at hv
        | some v =>
          have hv := i64_of_u32 hi3'
          rw [ht64v] at hv
          have : v = t := UScalar.eq_of_val_eq (by omega)
          rw [← this]; exact ho
    · rename_i hlab
      exact absurd (Result.ok_injective ht).symm hnt

end BeamcProofs.Sim.VerifyBranchX86

import BeamcProofs.Sim.MachToIsa.VerifyKindX86
import BeamcProofs.Sim.MachToIsa.X86FrameEmit
import BeamcProofs.Top.NativeFrameDepth
import BeamcProofs.Top.NativeEncodedInX86Cert
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Sim.MachToIsa.IsaMachEvRel

/-!
# `MOVES-ENC` on x86-64 from the certified validator (LV, for K2's `nativeMachEv_x86`)

`MovesEnc addr prog` (`Top/NativeFrameDepth.lean`): every op but a `Label` and a zero `FrameEnter` /
`FrameExit` has bytes, so the next op's address is not its own. On x86-64 the op address is ENC-IN's
`encAddr` (`layout_ops`): op `k` is step `k` (one op per step), and the next op is `len` bytes on,
`len` what the walk checked for step `k`:

* a step with an expectation `ex` (every op but a local branch): `check_bytes` returns `ex.bytes`'s
  length (`check_bytes_len`), and `ex.bytes` is what the step's rule appended to the emitter past the
  phase padding (`expect_x86_bytes`). Every rule of the narrow build appends at least one byte for
  such an op (`rule_grows`): the `OP` rule is `emit_op`, which appends an instruction for every op but
  a `Label`, a zero frame op, `CallRt` and `GrowStack` (`emit_op_lt`; the frame ops by
  `x86_emit_frameEnter` / `x86_emit_frameExit`); the `PRIM` rule is a `mov` (`emit_primitive_id`),
  the `RT` rule a `call` (`runtime_call`), the `GROW_CALL` rule a `mov` and a `call`.
* a local branch step (no expectation): the branch is `opc ++ dbs`, a decoded instruction
  (`x86_branch_len_read`), so at least one byte.

Read backwards: each emitter primitive, given that it returned, appended (`*_lt`) or did not shrink
(`*_le`) the buffer; no buffer bound is needed. Nothing in the Rust changes.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.MovesEncX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err)
open BeamcProofs.Sim.MachEv


open Lean Elab Tactic Meta in
/-- Fail fast unless `h : lhs = _` with `lhs` a monadic bind (so `bind_eq_ok` never has to unfold
`h`'s left-hand side to find one). -/
def checkBind (h : TSyntax `ident) : TacticM Unit := withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let ty ← instantiateMVars d.type
  let some (_, lhs, _) := ty.eq? | throwError "bpeel: not an equation"
  let some n := lhs.getAppFn.constName? | throwError "bpeel: no head"
  unless n.components.getLast? == some `bind do throwError "bpeel: not a bind"

open Lean Elab Tactic Meta in
/-- `mred h`: reduce the head `match` (or `let`, or beta-redex) of `h`'s left-hand side once. -/
elab "mred " h:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let ty ← instantiateMVars d.type
  let some (_, lhs, rhs) := ty.eq? | throwError "mred: not an equation"
  let lhs' ← whnfCore lhs
  if lhs' == lhs then throwError m!"mred: head {lhs.getAppFn} not reducible"
  let g ← getMainGoal
  let g' ← g.replaceLocalDeclDefEq d.fvarId (← mkEq lhs' rhs)
  replaceMainGoal [g']

open Lean Elab Tactic Meta in
/-- Read the head bind of `h` (`h` becomes the continuation; `hx`, if named, the bound equation).
A pair-valued bind (`let (a, b) ← m`) is split at once and the continuation's `match` reduced. -/
def peelCore (h : TSyntax `ident) (named : Bool) : TacticM Unit := do
  checkBind h
  let pair ← withMainContext do
    let d ← getLocalDeclFromUserName h.getId
    let some (_, lhs, _) := (← instantiateMVars d.type).eq? | return 0
    let args := lhs.getAppArgs
    let some m := args[args.size - 2]? | return 0
    let ty ← whnfR (← inferType m)
    let some t := ty.getAppArgs.back? | return 0
    let mut t ← whnfR t
    let mut k := 0
    while t.isAppOf ``Prod do
      k := k + 1
      t ← whnfR t.appArg!
    return k
  let hx := mkIdent (if named then `hx else `_hx)
  if pair ≥ 1 then
    let tac ← match pair with
      | 1 => `(tactic| obtain ⟨⟨_, _⟩, $hx:ident, $h:ident⟩ := (bind_eq_ok _ _ _).mp $h:ident)
      | 2 => `(tactic| obtain ⟨⟨_, _, _⟩, $hx:ident, $h:ident⟩ := (bind_eq_ok _ _ _).mp $h:ident)
      | 3 => `(tactic| obtain ⟨⟨_, _, _, _⟩, $hx:ident, $h:ident⟩ := (bind_eq_ok _ _ _).mp $h:ident)
      | _ => `(tactic| obtain ⟨⟨_, _, _, _, _⟩, $hx:ident, $h:ident⟩ := (bind_eq_ok _ _ _).mp $h:ident)
    evalTactic tac
    evalTactic (← `(tactic| first | (mred $h:ident) | (simp at $h:ident) | skip))
  else
    evalTactic (← `(tactic| obtain ⟨_, $hx:ident, $h:ident⟩ := (bind_eq_ok _ _ _).mp $h:ident))
  unless named do evalTactic (← `(tactic| clear $hx:ident))

open Lean Elab Tactic in
/-- `bpeel h`: read the head bind of `h`. -/
elab "bpeel " h:ident : tactic => peelCore h false

open Lean Elab Tactic in
/-- `bpeelx h`: as `bpeel h`, naming the bound computation's equation `hx`. -/
elab "bpeelx " h:ident : tactic => peelCore h true

set_option hygiene false in
/-- `vsplit` that closes the error branch without unifying `h` against `ok _ = ok _`. -/
macro "vsplit'" : tactic => `(tactic| (
  try dsimp only at h
  split at h <;> try (bpeel h; have hh := Result.ok_injective h; simp at hh; done)))

set_option hygiene false in
/-- An error leaf, read without unfolding. -/
macro "verr_fast" : tactic => `(tactic| first
  | (have hh := Result.ok_injective h; simp at hh; done)
  | (bpeel h; have hh := Result.ok_injective h; simp at hh; done))

/-! ## Emitter primitives read backwards -/

theorem b_len {e e' : encode.x86_64.X86Emitter} {x : Std.U8}
    (h : encode.x86_64.X86Emitter.b e x = ok e') : e'.buf.val.length = e.buf.val.length + 1 := by
  unfold encode.x86_64.X86Emitter.b at h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  simp [BeamcProofs.Ssa.push_ok _ _ _ hv]

theorem rex_le {e e' : encode.x86_64.X86Emitter} {w : Bool} {r x base : Std.U8} {force : Bool}
    (h : encode.x86_64.X86Emitter.rex e w r x base force = ok e') :
    e.buf.val.length ≤ e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.rex at h
  try simp only [lift, bind_ok] at h
  repeat (bpeel h)
  split at h
  · have := b_len h; omega
  · split at h
    · have := b_len h; omega
    · cases Result.ok_injective h; exact le_rfl

theorem opcode_len {e e' : encode.x86_64.X86Emitter} {op : Slice Std.U8}
    (h : encode.x86_64.X86Emitter.opcode e op = ok e') :
    e'.buf.val.length = e.buf.val.length + op.val.length := by
  unfold encode.x86_64.X86Emitter.opcode encode.x86_64.X86Emitter.opcode_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun p => p.2.val ≤ op.val.length ∧ p.1.buf.val.length = e.buf.val.length + p.2.val)
    (fun r => r.buf.val.length = e.buf.val.length + op.val.length) ?_ ?_ (e, 0#usize) e'
    ⟨by simp, by simp⟩ h
  · rintro ⟨e1, i⟩ ⟨e2, i'⟩ ⟨hi, hl⟩ hb
    simp only [encode.x86_64.X86Emitter.opcode_loop.body] at hb
    split at hb
    · rename_i hlt
      have hlt' : i.val < op.val.length := by
        first | exact hlt | (simp [Slice.len] at hlt; omega) | scalar_tac
      obtain ⟨y, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨e3, he3, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i3, hi3, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
      have := b_len he3
      have := uadd_val hi3
      simp only at this ⊢
      constructor <;> simp at * <;> omega
    · simp at hb
  · rintro ⟨e1, i⟩ r ⟨hi, hl⟩ hb
    simp only [encode.x86_64.X86Emitter.opcode_loop.body] at hb
    split at hb
    · obtain ⟨y, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨e3, he3, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i3, hi3, hb⟩ := (bind_eq_ok _ _ _).mp hb
      simp at hb
    · rename_i hge
      have hge' : ¬ i.val < op.val.length := by
        first | exact hge | (simp [Slice.len] at hge; omega) | scalar_tac
      cases Result.ok_injective hb
      dsimp only at *
      omega

theorem put_u32_le {v v' : alloc.vec.Vec Std.U8} {x : Std.U32} (h : encode.put_u32 v x = ok v') :
    v.val.length ≤ v'.val.length := by
  unfold encode.put_u32 encode.put_u32_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun p => v.val.length ≤ p.1.val.length)
    (fun r => v.val.length ≤ r.val.length) ?_ ?_ (v, 0#i32) v' (le_refl _) h
  · rintro ⟨b, i⟩ ⟨b', i'⟩ hI hb
    simp only [encode.put_u32_loop.body] at hb
    split at hb
    · try simp only [lift, bind_ok] at hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      try simp only [lift, bind_ok] at hb
      obtain ⟨b1, hb1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
      have := BeamcProofs.Ssa.push_ok _ _ _ hb1
      simp only at hI ⊢
      rw [this]; simp; omega
    · simp at hb
  · rintro ⟨b, i⟩ r hI hb
    simp only [encode.put_u32_loop.body] at hb
    split at hb
    · try simp only [lift, bind_ok] at hb
      repeat (bpeel hb)
      simp at hb
    · cases Result.ok_injective hb; exact hI

theorem put_u64_le {v v' : alloc.vec.Vec Std.U8} {x : Std.U64} (h : encode.put_u64 v x = ok v') :
    v.val.length ≤ v'.val.length := by
  unfold encode.put_u64 encode.put_u64_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun p => v.val.length ≤ p.1.val.length)
    (fun r => v.val.length ≤ r.val.length) ?_ ?_ (v, 0#i32) v' (le_refl _) h
  · rintro ⟨b, i⟩ ⟨b', i'⟩ hI hb
    simp only [encode.put_u64_loop.body] at hb
    split at hb
    · try simp only [lift, bind_ok] at hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      try simp only [lift, bind_ok] at hb
      obtain ⟨b1, hb1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
      have := BeamcProofs.Ssa.push_ok _ _ _ hb1
      simp only at hI ⊢
      rw [this]; simp; omega
    · simp at hb
  · rintro ⟨b, i⟩ r hI hb
    simp only [encode.put_u64_loop.body] at hb
    split at hb
    · try simp only [lift, bind_ok] at hb
      repeat (bpeel hb)
      simp at hb
    · cases Result.ok_injective hb; exact hI

/-- The growth lemma of an emitter primitive, by its name (looked up, never unified against). -/
def growLemma : Lean.Name → Option Lean.Name
  | `beamc_core.encode.x86_64.X86Emitter.b => some `BeamcProofs.Top.MovesEncX86.b_len
  | `beamc_core.encode.x86_64.X86Emitter.rex => some `BeamcProofs.Top.MovesEncX86.rex_le
  | `beamc_core.encode.x86_64.X86Emitter.opcode => some `BeamcProofs.Top.MovesEncX86.opcode_len
  | `beamc_core.encode.x86_64.X86Emitter.op_rr => some `BeamcProofs.Top.MovesEncX86.op_rr_lt
  | `beamc_core.encode.x86_64.X86Emitter.op_mem => some `BeamcProofs.Top.MovesEncX86.op_mem_lt
  | `beamc_core.encode.x86_64.X86Emitter.sse_rr => some `BeamcProofs.Top.MovesEncX86.sse_rr_lt
  | `beamc_core.encode.x86_64.X86Emitter.movaps => some `BeamcProofs.Top.MovesEncX86.movaps_lt
  | `beamc_core.encode.x86_64.X86Emitter.float_sd => some `BeamcProofs.Top.MovesEncX86.float_sd_lt
  | `beamc_core.encode.x86_64.X86Emitter.mov_rr => some `BeamcProofs.Top.MovesEncX86.mov_rr_lt
  | `beamc_core.encode.x86_64.X86Emitter.mov_ri => some `BeamcProofs.Top.MovesEncX86.mov_ri_lt
  | `beamc_core.encode.x86_64.X86Emitter.alu_digit_ri => some `BeamcProofs.Top.MovesEncX86.alu_digit_ri_lt
  | `beamc_core.encode.x86_64.X86Emitter.alu_ri => some `BeamcProofs.Top.MovesEncX86.alu_ri_lt
  | `beamc_core.encode.x86_64.X86Emitter.alu_rr => some `BeamcProofs.Top.MovesEncX86.alu_rr_lt
  | `beamc_core.encode.x86_64.X86Emitter.push_reg => some `BeamcProofs.Top.MovesEncX86.push_reg_lt
  | `beamc_core.encode.x86_64.X86Emitter.pop_reg => some `BeamcProofs.Top.MovesEncX86.pop_reg_lt
  | `beamc_core.encode.x86_64.X86Emitter.cqo => some `BeamcProofs.Top.MovesEncX86.cqo_lt
  | `beamc_core.encode.x86_64.X86Emitter.idiv => some `BeamcProofs.Top.MovesEncX86.idiv_lt
  | `beamc_core.encode.x86_64.X86Emitter.load => some `BeamcProofs.Top.MovesEncX86.load_lt
  | `beamc_core.encode.x86_64.X86Emitter.store => some `BeamcProofs.Top.MovesEncX86.store_lt
  | `beamc_core.encode.x86_64.X86Emitter.lea => some `BeamcProofs.Top.MovesEncX86.lea_lt
  | `beamc_core.encode.x86_64.X86Emitter.movsd_load => some `BeamcProofs.Top.MovesEncX86.movsd_load_lt
  | `beamc_core.encode.x86_64.X86Emitter.movsd_store => some `BeamcProofs.Top.MovesEncX86.movsd_store_lt
  | `beamc_core.encode.x86_64.X86Emitter.shift => some `BeamcProofs.Top.MovesEncX86.shift_lt
  | `beamc_core.encode.x86_64.X86Emitter.cmp_rr => some `BeamcProofs.Top.MovesEncX86.cmp_rr_lt
  | `beamc_core.encode.x86_64.X86Emitter.cmp_ri => some `BeamcProofs.Top.MovesEncX86.cmp_ri_lt
  | `beamc_core.encode.x86_64.X86Emitter.setcc => some `BeamcProofs.Top.MovesEncX86.setcc_lt
  | `beamc_core.encode.x86_64.X86Emitter.ret => some `BeamcProofs.Top.MovesEncX86.ret_lt
  | `beamc_core.encode.x86_64.X86Emitter.ud2 => some `BeamcProofs.Top.MovesEncX86.ud2_lt
  | `beamc_core.encode.x86_64.X86Emitter.load_idx => some `BeamcProofs.Top.MovesEncX86.load_idx_lt
  | `beamc_core.encode.x86_64.X86Emitter.bswap => some `BeamcProofs.Top.MovesEncX86.bswap_lt
  | `beamc_core.encode.x86_64.X86Emitter.ror_ri => some `BeamcProofs.Top.MovesEncX86.ror_ri_lt
  | `beamc_core.encode.x86_64.X86Emitter.movq_x_r => some `BeamcProofs.Top.MovesEncX86.movq_x_r_lt
  | `beamc_core.encode.x86_64.X86Emitter.movq_r_x => some `BeamcProofs.Top.MovesEncX86.movq_r_x_lt
  | `beamc_core.encode.x86_64.X86Emitter.mov_any => some `BeamcProofs.Top.MovesEncX86.mov_any_lt
  | `beamc_core.encode.x86_64.X86Emitter.float_bin => some `BeamcProofs.Top.MovesEncX86.float_bin_lt
  | `beamc_core.encode.x86_64.X86Emitter.sqrtsd => some `BeamcProofs.Top.MovesEncX86.sqrtsd_lt
  | `beamc_core.encode.x86_64.X86Emitter.xorpd => some `BeamcProofs.Top.MovesEncX86.xorpd_lt
  | `beamc_core.encode.x86_64.X86Emitter.pcmpeqd => some `BeamcProofs.Top.MovesEncX86.pcmpeqd_lt
  | `beamc_core.encode.x86_64.X86Emitter.psllq_ri => some `BeamcProofs.Top.MovesEncX86.psllq_ri_lt
  | `beamc_core.encode.x86_64.X86Emitter.xorps => some `BeamcProofs.Top.MovesEncX86.xorps_lt
  | `beamc_core.encode.x86_64.X86Emitter.cvtsi2sd => some `BeamcProofs.Top.MovesEncX86.cvtsi2sd_lt
  | `beamc_core.encode.x86_64.X86Emitter.cvttsd2si => some `BeamcProofs.Top.MovesEncX86.cvttsd2si_lt
  | `beamc_core.encode.x86_64.X86Emitter.ucomisd => some `BeamcProofs.Top.MovesEncX86.ucomisd_lt
  | `beamc_core.encode.x86_64.X86Emitter.jmp32 => some `BeamcProofs.Top.MovesEncX86.jmp32_lt
  | `beamc_core.encode.x86_64.X86Emitter.jcc32 => some `BeamcProofs.Top.MovesEncX86.jcc32_lt
  | `beamc_core.encode.x86_64.X86Emitter.call32 => some `BeamcProofs.Top.MovesEncX86.call32_lt
  | `beamc_core.encode.x86_64.X86Emitter.lea_rip => some `BeamcProofs.Top.MovesEncX86.lea_rip_lt
  | `beamc_core.encode.put_u32 => some `BeamcProofs.Top.MovesEncX86.put_u32_le
  | `beamc_core.encode.put_u64 => some `BeamcProofs.Top.MovesEncX86.put_u64_le
  | _ => none

open Lean Elab Tactic Meta in
/-- `gfact h`: if `h : prim .. = ok _` for a primitive with a growth lemma, replace `h` by its growth
fact; `gfact! h` fails otherwise. -/
def gfactCore (h : TSyntax `ident) (strict : Bool) : TacticM Unit := withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let ty ← instantiateMVars d.type
  let some (_, lhs, _) := ty.eq? | if strict then throwError "gfact: not an equation" else return
  let some n := lhs.getAppFn.constName? | if strict then throwError "gfact: no head" else return
  let some lem := growLemma n | if strict then throwError "gfact: no lemma" else return
  evalTactic (← `(tactic| replace $h:ident := $(mkIdent lem) $h:ident))

elab "gfact " h:ident : tactic => gfactCore h false
elab "gfact! " h:ident : tactic => gfactCore h true

open Lean Elab Tactic Meta in
/-- `ppair h`: `h`'s left-hand side matches on a pair variable (`let (a, b) := w`): split `w`. -/
elab "ppair " h:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let ty ← instantiateMVars d.type
  let some (_, lhs, _) := ty.eq? | throwError "ppair: not an equation"
  let some app ← matchMatcherApp? lhs | throwError "ppair: not a match"
  let #[x] := app.discrs | throwError "ppair: not one discriminant"
  unless x.isFVar do throwError "ppair: discriminant not a variable"
  let xs ← Term.exprToSyntax x
  evalTactic (← `(tactic| rcases $xs:term with ⟨_, _⟩))
  evalTactic (← `(tactic| dsimp only at *))

set_option hygiene false in
/-- Peel the head of `h`: a `lift`, a bind (reading a returned emitter primitive's growth), or a
branch. -/
macro "gpeel" : tactic => `(tactic| first
  | (simp only [lift, bind_ok] at h)
  | (bpeelx h
     first
       | gfact! hx
       | (split at hx <;> first | gfact! hx | (have hh := Result.ok_injective hx; subst hh) | skip)
       | skip
     try dsimp only at hx)
  | (split at h)
  | (ppair h))

set_option hygiene false in
/-- Close a leaf: `h` is a returned primitive (its growth) or a final `ok`. -/
macro "gclose" : tactic => `(tactic| first
  | (gfact! h; first | omega | (simp at *; omega))
  | (have hh := Result.ok_injective h; subst hh; (try dsimp only at *); omega)
  | (obtain ⟨-, rfl, -⟩ := h; (try dsimp only at *); omega)
  | (have hh := Result.ok_injective h; simp only [Prod.mk.injEq] at hh; obtain ⟨-, rfl, -⟩ := hh;
     (try dsimp only at *); omega))

macro "grow" : tactic => `(tactic| ((repeat' gpeel) <;> gclose))

theorem op_rr_lt {e e' : encode.x86_64.X86Emitter} {w : Bool} {op : Slice Std.U8} {reg rm : Std.U8}
    {force : Bool} (h : encode.x86_64.X86Emitter.op_rr e w op reg rm force = ok e') :
    e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.op_rr at h; grow

theorem op_mem_lt {e e' : encode.x86_64.X86Emitter} {w : Bool} {op : Slice Std.U8} {reg base : Std.U8}
    {disp : Std.I32} (h : encode.x86_64.X86Emitter.op_mem e w op reg base disp = ok e') :
    e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.op_mem at h; grow

theorem sse_rr_lt {e e' : encode.x86_64.X86Emitter} {p : Std.U8} {w : Bool} {op reg rm : Std.U8}
    (h : encode.x86_64.X86Emitter.sse_rr e p w op reg rm = ok e') :
    e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.sse_rr at h; grow

theorem movaps_lt {e e' : encode.x86_64.X86Emitter} {d s : Std.U8}
    (h : encode.x86_64.X86Emitter.movaps e d s = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.movaps at h; grow

theorem float_sd_lt {e e' : encode.x86_64.X86Emitter} {op : mach.FloatBin} {d s : Std.U8}
    (h : encode.x86_64.X86Emitter.float_sd e op d s = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.float_sd at h; grow

theorem mov_rr_lt {e e' : encode.x86_64.X86Emitter} {d s : Std.U8}
    (h : encode.x86_64.X86Emitter.mov_rr e d s = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.mov_rr at h; grow

theorem mov_ri_lt {e e' : encode.x86_64.X86Emitter} {d : Std.U8} {imm : Std.U64}
    (h : encode.x86_64.X86Emitter.mov_ri e d imm = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.mov_ri at h; grow

theorem alu_digit_ri_lt {e e' : encode.x86_64.X86Emitter} {dg d : Std.U8} {imm : Std.I32}
    (h : encode.x86_64.X86Emitter.alu_digit_ri e dg d imm = ok e') :
    e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.alu_digit_ri at h; grow

theorem alu_ri_lt {e e' : encode.x86_64.X86Emitter} {op : mach.AluOp} {d : Std.U8} {imm : Std.I32}
    (h : encode.x86_64.X86Emitter.alu_ri e op d imm = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.alu_ri at h; grow

theorem alu_rr_lt {e e' : encode.x86_64.X86Emitter} {op : mach.AluOp} {d s : Std.U8}
    (h : encode.x86_64.X86Emitter.alu_rr e op d s = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.alu_rr at h; grow

theorem push_reg_lt {e e' : encode.x86_64.X86Emitter} {r : Std.U8}
    (h : encode.x86_64.X86Emitter.push_reg e r = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.push_reg at h; grow

theorem pop_reg_lt {e e' : encode.x86_64.X86Emitter} {r : Std.U8}
    (h : encode.x86_64.X86Emitter.pop_reg e r = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.pop_reg at h; grow

theorem cqo_lt {e e' : encode.x86_64.X86Emitter}
    (h : encode.x86_64.X86Emitter.cqo e = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.cqo at h; grow

theorem idiv_lt {e e' : encode.x86_64.X86Emitter} {r : Std.U8}
    (h : encode.x86_64.X86Emitter.idiv e r = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.idiv at h; grow

theorem load_lt {e e' : encode.x86_64.X86Emitter} {d b : Std.U8} {disp : Std.I32}
    (h : encode.x86_64.X86Emitter.load e d b disp = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.load at h; grow

theorem store_lt {e e' : encode.x86_64.X86Emitter} {d b : Std.U8} {disp : Std.I32}
    (h : encode.x86_64.X86Emitter.store e d b disp = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.store at h; grow

theorem lea_lt {e e' : encode.x86_64.X86Emitter} {d b : Std.U8} {disp : Std.I32}
    (h : encode.x86_64.X86Emitter.lea e d b disp = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.lea at h; grow

theorem movsd_load_lt {e e' : encode.x86_64.X86Emitter} {d b : Std.U8} {disp : Std.I32}
    (h : encode.x86_64.X86Emitter.movsd_load e d b disp = ok e') :
    e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.movsd_load at h; grow

theorem movsd_store_lt {e e' : encode.x86_64.X86Emitter} {d b : Std.U8} {disp : Std.I32}
    (h : encode.x86_64.X86Emitter.movsd_store e d b disp = ok e') :
    e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.movsd_store at h; grow

theorem shift_lt {e e' : encode.x86_64.X86Emitter} {op : mach.ShiftOp} {d a : Std.U8}
    (h : encode.x86_64.X86Emitter.shift e op d a = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.shift at h; grow

theorem cmp_rr_lt {e e' : encode.x86_64.X86Emitter} {a b : Std.U8}
    (h : encode.x86_64.X86Emitter.cmp_rr e a b = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.cmp_rr at h; grow

theorem cmp_ri_lt {e e' : encode.x86_64.X86Emitter} {a : Std.U8} {imm : Std.I32}
    (h : encode.x86_64.X86Emitter.cmp_ri e a imm = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.cmp_ri at h; grow

theorem setcc_lt {e e' : encode.x86_64.X86Emitter} {c : mach.Cond} {d : Std.U8}
    (h : encode.x86_64.X86Emitter.setcc e c d = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.setcc at h; grow

theorem ret_lt {e e' : encode.x86_64.X86Emitter}
    (h : encode.x86_64.X86Emitter.ret e = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.ret at h; grow

theorem ud2_lt {e e' : encode.x86_64.X86Emitter}
    (h : encode.x86_64.X86Emitter.ud2 e = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.ud2 at h; grow

theorem load_idx_lt {e e' : encode.x86_64.X86Emitter} {d b i s : Std.U8}
    (h : encode.x86_64.X86Emitter.load_idx e d b i s = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.load_idx at h; grow

theorem bswap_lt {e e' : encode.x86_64.X86Emitter} {d : Std.U8} {wide : Bool}
    (h : encode.x86_64.X86Emitter.bswap e d wide = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.bswap at h; grow

theorem ror_ri_lt {e e' : encode.x86_64.X86Emitter} {d a : Std.U8}
    (h : encode.x86_64.X86Emitter.ror_ri e d a = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.ror_ri at h; grow

theorem movq_x_r_lt {e e' : encode.x86_64.X86Emitter} {x r : Std.U8}
    (h : encode.x86_64.X86Emitter.movq_x_r e x r = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.movq_x_r at h; grow

theorem movq_r_x_lt {e e' : encode.x86_64.X86Emitter} {x r : Std.U8}
    (h : encode.x86_64.X86Emitter.movq_r_x e x r = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.movq_r_x at h; grow

theorem mov_any_lt {e e' : encode.x86_64.X86Emitter} {d s : Std.U8}
    (h : encode.x86_64.X86Emitter.mov_any e d s = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.mov_any at h; grow

theorem float_bin_lt {e e' : encode.x86_64.X86Emitter} {op : mach.FloatBin} {d a b : Std.U8}
    (h : encode.x86_64.X86Emitter.float_bin e op d a b = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.float_bin at h; grow

theorem sqrtsd_lt {e e' : encode.x86_64.X86Emitter} {d s : Std.U8}
    (h : encode.x86_64.X86Emitter.sqrtsd e d s = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.sqrtsd at h; grow

theorem xorpd_lt {e e' : encode.x86_64.X86Emitter} {d s : Std.U8}
    (h : encode.x86_64.X86Emitter.xorpd e d s = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.xorpd at h; grow

theorem pcmpeqd_lt {e e' : encode.x86_64.X86Emitter} {d s : Std.U8}
    (h : encode.x86_64.X86Emitter.pcmpeqd e d s = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.pcmpeqd at h; grow

theorem psllq_ri_lt {e e' : encode.x86_64.X86Emitter} {x a : Std.U8}
    (h : encode.x86_64.X86Emitter.psllq_ri e x a = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.psllq_ri at h; grow

theorem xorps_lt {e e' : encode.x86_64.X86Emitter} {d s : Std.U8}
    (h : encode.x86_64.X86Emitter.xorps e d s = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.xorps at h; grow

theorem cvtsi2sd_lt {e e' : encode.x86_64.X86Emitter} {d s : Std.U8}
    (h : encode.x86_64.X86Emitter.cvtsi2sd e d s = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.cvtsi2sd at h; grow

theorem cvttsd2si_lt {e e' : encode.x86_64.X86Emitter} {d s : Std.U8}
    (h : encode.x86_64.X86Emitter.cvttsd2si e d s = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.cvttsd2si at h; grow

theorem ucomisd_lt {e e' : encode.x86_64.X86Emitter} {d s : Std.U8}
    (h : encode.x86_64.X86Emitter.ucomisd e d s = ok e') : e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.X86Emitter.ucomisd at h; grow

/-- The pair-returning primitives (`jmp32`, `jcc32`, `call32`, `lea_rip`). -/
theorem jmp32_lt {e : encode.x86_64.X86Emitter} {p : Std.Usize × encode.x86_64.X86Emitter}
    (h : encode.x86_64.X86Emitter.jmp32 e = ok p) : e.buf.val.length < p.2.buf.val.length := by
  unfold encode.x86_64.X86Emitter.jmp32 at h; grow

theorem jcc32_lt {e : encode.x86_64.X86Emitter} {c : mach.Cond}
    {p : Std.Usize × encode.x86_64.X86Emitter}
    (h : encode.x86_64.X86Emitter.jcc32 e c = ok p) : e.buf.val.length < p.2.buf.val.length := by
  unfold encode.x86_64.X86Emitter.jcc32 at h; grow

theorem call32_lt {e : encode.x86_64.X86Emitter} {p : Std.Usize × encode.x86_64.X86Emitter}
    (h : encode.x86_64.X86Emitter.call32 e = ok p) : e.buf.val.length < p.2.buf.val.length := by
  unfold encode.x86_64.X86Emitter.call32 at h; grow

theorem lea_rip_lt {e : encode.x86_64.X86Emitter} {d : Std.U8}
    {p : Std.Usize × encode.x86_64.X86Emitter}
    (h : encode.x86_64.X86Emitter.lea_rip e d = ok p) : e.buf.val.length < p.2.buf.val.length := by
  unfold encode.x86_64.X86Emitter.lea_rip at h; grow

/-! ## `emit_op` -/

/-- The ops `emit_op` reads here backwards: all but a `Label`, the frame ops (forwards, below),
`CallRt` and `GrowStack` (the `RT` / `GROW_CALL` rules lower them first). -/
def GrowOp : mach.MachOp → Prop
  | .Label _ | .CallRt _ _ | .GrowStack _ | .FrameEnter _ | .FrameExit _ => False
  | _ => True

set_option maxHeartbeats 1600000 in
theorem emit_op_lt {e e' : encode.x86_64.X86Emitter} {st st' : encode.x86_64.OpsState}
    {ops : Slice mach.MachOp} {i : Std.Usize} {pb : Std.U32} {n : Std.Usize} {op : mach.MachOp}
    (hop : ops.val[i.val]? = some op) (hg : GrowOp op)
    (h : encode.x86_64.emit_op e st ops i pb = ok (n, e', st')) :
    e.buf.val.length < e'.buf.val.length := by
  unfold encode.x86_64.emit_op at h
  rw [slice_index_ok' ops i op hop, bind_ok] at h
  cases op <;> (try exact hg.elim) <;> (try dsimp only at h) <;> grow

/-! ## The frame ops (forwards) -/

theorem frameEnterBytes_pos {frame m : Nat} (h : frame ≠ 0) : 0 < (frameEnterBytes frame m).length := by
  unfold frameEnterBytes
  rw [if_neg h]
  rcases hc : x86CsrSaved m with _ | ⟨r, rs⟩
  · have hr : frameRem frame m = frame := by simp [frameRem, hc]
    rw [hr, if_neg h]
    unfold rspImmBytes
    split <;> simp
  · have hp : 0 < (pushBytes r).length := by unfold pushBytes; split <;> simp
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append]
    omega

theorem frameExitBytes_pos {frame m : Nat} (h : frame ≠ 0) : 0 < (frameExitBytes frame m).length := by
  unfold frameExitBytes
  rw [if_neg h]
  rcases hc : x86CsrSaved m with _ | ⟨r, rs⟩
  · have hr : frameRem frame m = frame := by simp [frameRem, hc]
    rw [hr, if_neg h]
    unfold rspImmBytes
    split <;> simp
  · have hp : 0 < (popBytes r).length := by unfold popBytes; split <;> simp
    simp only [List.flatMap_cons, List.length_append]
    omega

theorem emit_op_frame_lt {e e' : encode.x86_64.X86Emitter} {st st' : encode.x86_64.OpsState}
    {ops : Slice mach.MachOp} {i : Std.Usize} {pb : Std.U32} {n : Std.Usize} {fr : Std.U32}
    {op : mach.MachOp} (hop : ops.val[i.val]? = some op)
    (hfr : op = .FrameEnter fr ∨ op = .FrameExit fr) (h0 : fr.val ≠ 0) (h31 : fr.val < 2 ^ 31)
    (hm : st.saved_csr_mask.val < 8) (hb : e.buf.val.length + 13 ≤ U32.max)
    (h : encode.x86_64.emit_op e st ops i pb = ok (n, e', st')) :
    e.buf.val.length < e'.buf.val.length := by
  rcases hfr with rfl | rfl
  · obtain ⟨e2, h2, hb2⟩ := x86_emit_frameEnter e st ops i pb fr hop hm h31 hb
    rw [h2] at h
    have hh := Result.ok_injective h
    simp only [Prod.mk.injEq] at hh
    obtain ⟨-, rfl, -⟩ := hh
    have := frameEnterBytes_pos (m := st.saved_csr_mask.val) h0
    rw [hb2, List.length_append]; omega
  · obtain ⟨e2, h2, hb2⟩ := x86_emit_frameExit e st ops i pb fr hop hm h31 hb
    rw [h2] at h
    have hh := Result.ok_injective h
    simp only [Prod.mk.injEq] at hh
    obtain ⟨-, rfl, -⟩ := hh
    have := frameExitBytes_pos (m := st.saved_csr_mask.val) h0
    rw [hb2, List.length_append]; omega

/-! ## The narrow rules -/

theorem kind_ne {a b : Std.U8} (h : a.val ≠ b.val) : a ≠ b := fun he => h (congrArg UScalar.val he)

set_option hygiene false in
macro "rule_zero" : tactic => `(tactic| (
  have hh := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hh
  exact absurd (congrArg UScalar.val hh.1) (by simp)))

set_option maxHeartbeats 1600000 in
/-- **A narrow rule that took a non-label op appended at least one byte.** -/
theorem rule_grows {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {em em' : encode.verify.X86Em} {sites sites' : encode.native.cold_copies.Sites}
    {rel rel' : alloc.vec.Vec encode.Relocation} {op : mach.MachOp}
    (hop : f.ops.val[s.first.val]? = some op)
    (hfr0 : ∀ fr, op = .FrameEnter fr ∨ op = .FrameExit fr → fr.val ≠ 0)
    (hfr31 : ∀ fr, op = .FrameEnter fr ∨ op = .FrameExit fr → fr.val < 2 ^ 31)
    (hnl : ∀ l, op ≠ .Label l)
    (hm : em.st.saved_csr_mask.val < 8) (hb : em.e.buf.val.length + 13 ≤ U32.max)
    (hk : s.kind = encode.verify.STEP_OP ∨ s.kind = encode.verify.STEP_PRIM ∨
      s.kind = encode.verify.STEP_RT ∨ s.kind = encode.verify.STEP_GROW_CALL)
    (hrt : ∀ y sp, op = .CallRt y sp → s.kind = encode.verify.STEP_RT)
    (hgr : ∀ fr, op = .GrowStack fr → s.kind = encode.verify.STEP_GROW_CALL)
    (h : encode.verify.x86_rule f s em sites rel false = ok (.Ok 1#usize, em', sites', rel')) :
    em.e.buf.val.length < em'.e.buf.val.length := by
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.MachOp) f.ops
      (UScalar.cast .Usize s.first) = ok op := vec_index_at f.ops _ op (by simpa using hop)
  have hop' : (alloc.vec.Vec.deref f.ops).val[(UScalar.cast .Usize s.first).val]? = some op := by
    simpa [alloc.vec.Vec.deref] using hop
  have v0 : encode.verify.STEP_OP.val = 0 := by simp [encode.verify.STEP_OP]
  have v2 : encode.verify.STEP_PRIM.val = 2 := by simp [encode.verify.STEP_PRIM]
  have v4 : encode.verify.STEP_RT.val = 4 := by simp [encode.verify.STEP_RT]
  have v9 : encode.verify.STEP_GROW_CALL.val = 9 := by simp [encode.verify.STEP_GROW_CALL]
  have v5 : encode.verify.STEP_SITES.val ≠ 2 ∧ encode.verify.STEP_SITES.val ≠ 4 ∧
      encode.verify.STEP_SITES.val ≠ 9 := by simp [encode.verify.STEP_SITES]
  unfold encode.verify.x86_rule at h
  rcases hk with hk | hk | hk | hk
  · -- `OP`: `emit_op` on the op
    rw [if_pos hk] at h
    unfold encode.verify.x86_rule_op at h
    simp only [lift, bind_ok, Bool.false_eq_true, ite_false] at h
    obtain ⟨⟨i, xe, os⟩, he, h⟩ := (bind_eq_ok _ _ _).mp h
    have hh := Result.ok_injective h
    simp only [Prod.mk.injEq] at hh
    obtain ⟨-, rfl, -, -⟩ := hh
    show em.e.buf.val.length < xe.buf.val.length
    by_cases hf : ∃ fr, op = .FrameEnter fr ∨ op = .FrameExit fr
    · obtain ⟨fr, hfr⟩ := hf
      exact emit_op_frame_lt hop' hfr (hfr0 fr hfr) (hfr31 fr hfr) hm hb he
    · refine emit_op_lt hop' ?_ he
      cases op with
      | Label l => exact hnl l rfl
      | CallRt y sp => have := hrt y sp rfl; rw [hk] at this; exact absurd (congrArg UScalar.val this) (by simp [v0, v4])
      | GrowStack fr => have := hgr fr rfl; rw [hk] at this; exact absurd (congrArg UScalar.val this) (by simp [v0, v9])
      | FrameEnter fr => exact absurd ⟨fr, .inl rfl⟩ hf
      | FrameExit fr => exact absurd ⟨fr, .inr rfl⟩ hf
      | _ => trivial
  · -- `PRIM`: a `mov`
    rw [if_neg (kind_ne (by rw [hk, v0, v2]; decide)), if_neg (kind_ne (by rw [hk, v2, v9]; decide)),
      if_neg (kind_ne (by rw [hk]; exact fun h => v5.1 (h.symm.trans v2))), if_pos hk] at h
    unfold encode.verify.x86_rule_prim at h
    simp only [lift, bind_ok, hix] at h
    cases op <;> (try rule_zero)
    obtain ⟨⟨xe, v⟩, he, h⟩ := (bind_eq_ok _ _ _).mp h
    have hh := Result.ok_injective h
    simp only [Prod.mk.injEq] at hh
    obtain ⟨-, rfl, -, -⟩ := hh
    show em.e.buf.val.length < xe.buf.val.length
    unfold encode.x86_64.emit_primitive_id at he
    obtain ⟨e1, h1, he⟩ := (bind_eq_ok _ _ _).mp he
    have := mov_ri_lt h1
    try simp only [lift, bind_ok] at he
    repeat (bpeel he)
    have hh := Result.ok_injective he
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, -⟩ := hh
    exact this
  · -- `RT`: a `call`
    rw [if_neg (kind_ne (by rw [hk, v0, v4]; decide)), if_neg (kind_ne (by rw [hk, v4, v9]; decide)),
      if_neg (kind_ne (by rw [hk]; exact fun h => v5.2.1 (h.symm.trans v4))),
      if_neg (kind_ne (by rw [hk, v4, v2]; decide)), if_pos hk] at h
    unfold encode.verify.x86_rule_rt at h
    simp only [lift, bind_ok, hix] at h
    cases op <;> (try rule_zero)
    obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨i1, xe, os⟩, he, h⟩ := (bind_eq_ok _ _ _).mp h
    have hh := Result.ok_injective h
    simp only [Prod.mk.injEq] at hh
    obtain ⟨-, rfl, -, -⟩ := hh
    show em.e.buf.val.length < xe.buf.val.length
    unfold encode.thunk_calls.runtime_call encode.thunk_calls.thunk_call at hmo1
    obtain ⟨_, -, hmo1⟩ := (bind_eq_ok _ _ _).mp hmo1
    obtain ⟨_, -, hmo1⟩ := (bind_eq_ok _ _ _).mp hmo1
    cases Result.ok_injective hmo1
    exact emit_op_lt (op := .CallFunc _ _) (by rfl) trivial he
  · -- `GROW_CALL`: a `mov`, then a `call`
    rw [if_neg (kind_ne (by rw [hk, v0, v9]; decide)), if_pos hk] at h
    obtain ⟨⟨r, em1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    have hh := Result.ok_injective h
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl, -, -⟩ := hh
    unfold encode.verify.x86_rule_grow_call at hr
    simp only [lift, bind_ok, hix] at hr
    cases op <;> (try (have hh := Result.ok_injective hr; simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hh; exact absurd (congrArg UScalar.val hh.1) (by simp)))
    obtain ⟨ex, hex, hr⟩ := (bind_eq_ok _ _ _).mp hr
    obtain ⟨⟨a, xe, os⟩, he, hr⟩ := (bind_eq_ok _ _ _).mp hr
    obtain ⟨⟨b, xe1, os1⟩, he1, hr⟩ := (bind_eq_ok _ _ _).mp hr
    obtain ⟨_, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
    have hh := Result.ok_injective hr
    simp only [Prod.mk.injEq] at hh
    obtain ⟨-, rfl⟩ := hh
    show em.e.buf.val.length < xe1.buf.val.length
    unfold encode.thunk_calls.x86_grow_stack encode.thunk_calls.thunk_call at hex
    try simp only [lift, bind_ok] at hex
    bpeelx hex
    bpeel hx
    cases Result.ok_injective hx
    cases Result.ok_injective hex
    have h1 := emit_op_lt (op := .MovRI _ _) (by rfl) trivial he
    have h2 := emit_op_lt (op := .CallFunc _ _) (by rfl) trivial he1
    omega

/-! ## The prepared expectation -/

/-- A step with an expectation, outside a call stub, has `expect_x86`'s (no stack shift). -/
theorem prepare_some {prog : mach.PhysMachProgram} {prims : encode.prim_table.PrimTable}
    {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {sites sites' : encode.native.cold_copies.Sites} {relocs relocs' : alloc.vec.Vec encode.Relocation}
    {ex : encode.verify.Expect} (hout : s.out = encode.verify.OUT_NONE)
    (h : encode.verify.prepare_x86_step prog prims f s sites relocs = ok (.Ok (some ex), sites', relocs')) :
    ∃ sites1, encode.verify.expect_x86 prog f s sites1 relocs false = ok (.Ok ex, sites', relocs') := by
  have hout1 : s.out ≠ encode.verify.OUT_CALL_FIRST := by
    rw [hout]; exact kind_ne (by simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST])
  have hout2 : s.out ≠ encode.verify.OUT_CALL_NEXT := by
    rw [hout]; exact kind_ne (by simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_NEXT])
  unfold encode.verify.prepare_x86_step at h
  simp only [lift, bind_ok] at h
  vsplit'
  obtain ⟨sites1, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · split at h
    · verr_absurd
    · have hh := Result.ok_injective h
      simp at hh
  · simp only [hout1, decide_false, hout2, ite_false] at h
    obtain ⟨⟨r, sites2, relocs1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    cases r with
    | Err e => branch_err e
    | Ok ex' =>
      branch_ok ex'
      have hh := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at hh
      obtain ⟨rfl, rfl, rfl⟩ := hh
      exact ⟨sites1, hr⟩

set_option maxHeartbeats 3000000 in
/-- **`expect_x86` on a one-op non-label step**: its rule took the op, from an emitter holding only
the phase padding (at most 255 bytes) and the function's saved-register mask; the expectation's
bytes are what the rule appended. -/
theorem expect_x86_bytes {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {sites sites' : encode.native.cold_copies.Sites}
    {relocs relocs' : alloc.vec.Vec encode.Relocation} {ex : encode.verify.Expect}
    {op : mach.MachOp} {b : Bool}
    (hc : s.count = 1#u32) (hop : f.ops.val[s.first.val]? = some op) (hnl : ∀ l, op ≠ .Label l)
    (h : encode.verify.expect_x86 prog f s sites relocs b = ok (.Ok ex, sites', relocs')) :
    ∃ (em0 em : encode.verify.X86Em) (sites0 : _) (rel0 : _) (sites1 : _) (rel1 : _),
      encode.verify.x86_rule f s em0 sites0 rel0 b = ok (.Ok 1#usize, em, sites1, rel1) ∧
      em0.st.saved_csr_mask = f.saved_csr_mask ∧ em0.e.buf.val.length ≤ 255 ∧
      ex.bytes.val.length = em.e.buf.val.length - em0.e.buf.val.length := by
  have hmax := usize_max_ge
  have hcnt : UScalar.cast .Usize s.count = 1#usize := UScalar.eq_of_val_eq (by rw [hc]; simp)
  unfold encode.verify.expect_x86 at h
  obtain ⟨first, hfirst, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨count, hcount, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hfirst : ok (UScalar.cast .Usize s.first) = ok first)
  cases Result.ok_injective (hcount : ok (UScalar.cast .Usize s.count) = ok count)
  rw [hcnt] at h
  rw [if_neg (by intro h0; have := congrArg UScalar.val h0; simp at this)] at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi := uadd_val hi
  have hlen : s.first.val < f.ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
  dsimp only at h
  rw [if_neg (show ¬ (i > alloc.vec.Vec.len f.ops) from by
    intro hc; have : (alloc.vec.Vec.len f.ops).val < i.val := hc; simp at this vi; omega)] at h
  -- the phase padding
  obtain ⟨e0, he0, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (he0 : ok { buf := alloc.vec.Vec.new Std.U8 } = ok e0)
  obtain ⟨e1, he1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨e1', he1', l1⟩ := VerifyX86.expect_loop0_len s.phase s.phase.val
    ⟨alloc.vec.Vec.new _⟩ 0#usize (by simp) (by clear h; simp; scalar_tac)
  cases Result.ok_injective (he1.symm.trans he1')
  replace l1 : e1.buf.val.length = s.phase.val := by
    rw [l1]; show List.length ([] : List Std.U8) + _ = _; simp
  have hph : s.phase.val ≤ 255 := by clear h; scalar_tac
  obtain ⟨base, hbase, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hbase : ok (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf)) = ok base)
  -- not a label
  obtain ⟨b0, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [VerifyLocalX86.label_only_nonLabel (by simpa [alloc.vec.Vec.deref] using hop) hnl] at hb
  cases Result.ok_injective hb
  rw [if_neg (by simp)] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨scr1, hscr1, h⟩ := (bind_eq_ok _ _ _).mp h
  -- the rule
  obtain ⟨⟨r, em, sites1, scr2⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r with u | e
  rotate_left
  · branch_err e
  branch_ok u
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · verr_absurd
  rename_i hne
  have hu' : u.val = 1 := by simpa using hne
  have hu : u = 1#usize := UScalar.eq_of_val_eq (by simp [hu'])
  subst hu
  refine ⟨_, _, _, _, _, _, hr, rfl, by simp only []; omega, ?_⟩
  bpeel h
  rw [if_neg (by simp)] at h
  vsplit'
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit'
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  bpeel h
  vsplit'
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit'
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r1 with v | e
  rotate_left
  · branch_err e
  branch_ok v
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨k, hkk, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hkk : ok (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf))) = ok k)
  obtain ⟨bytes1, hby, h⟩ := (bind_eq_ok _ _ _).mp h
  have vby := VerifyX86.expect_loop8_copy _ _ _ _ _ rfl hby
  have hkv : (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf))).val =
      e1.buf.val.length := by
    clear h; simp; scalar_tac
  have hbl : bytes1.val.length = em.e.buf.val.length - e1.buf.val.length := by
    rw [vby, hkv]; simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e3 := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e3
    obtain ⟨rfl, -, -⟩ := e3
    exact hbl
  · repeat' (first | (bpeel h) | (split at h))
    all_goals first
      | verr_fast
      | (have e3 := Result.ok_injective h
         simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e3
         obtain ⟨rfl, -, -⟩ := e3
         exact hbl)

/-! ## The checked length -/

theorem check_bytes_len {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc : Std.U32} {ex : encode.verify.Expect} {n : Std.U32}
    (htext : out.text.val.length ≤ U32.max)
    (h : encode.verify.check_bytes prog out prims w fi pc ex = ok (.Ok n, w')) :
    n.val = ex.bytes.val.length ∧ pc.val + ex.bytes.val.length ≤ out.text.val.length := by
  unfold encode.verify.check_bytes at h
  simp only [lift, bind_ok] at h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi2 := uadd_val hi2
  split at h
  · verr_absurd
  rename_i hle
  have hle' : i2.val ≤ out.text.val.length := by
    by_contra hc
    exact hle (by show (alloc.vec.Vec.len out.text).val < i2.val; simp; omega)
  have hbl : ex.bytes.val.length < 2 ^ 32 := by
    have : (alloc.vec.Vec.len ex.bytes).val = ex.bytes.val.length := by simp [alloc.vec.Vec.len]
    have := U32.max_eq
    omega
  have hfit : pc.val + ex.bytes.val.length ≤ out.text.val.length := by
    have : (alloc.vec.Vec.len ex.bytes).val = ex.bytes.val.length := by simp [alloc.vec.Vec.len]
    have hc := VerifyStepAddr.cast_usize_u32 pc
    simp at vi2
    omega
  suffices hn : n = UScalar.cast .U32 (alloc.vec.Vec.len ex.bytes) by
    rw [hn]; exact ⟨VerifyLocalX86.cast_len_small _ hbl, hfit⟩
  repeat' (first | (simp only [lift, bind_ok] at h) | (bpeel h) | (split at h))
  all_goals (try (first
    | verr_fast
    | (have e3 := Result.ok_injective h
       simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e3
       exact e3.1.symm)
    | (have e3 := Result.ok_injective h; simp at e3; done)
    | (obtain ⟨h1, -⟩ := h; exact h1.symm)
    | (obtain ⟨h1, -⟩ := h; subst h1; simp [alloc.vec.Vec.len])))
  all_goals (try (bpeel h))
  repeat' (first | (simp only [lift, bind_ok] at h) | (bpeel h) | (split at h))
  all_goals first
    | verr_fast
    | (have e3 := Result.ok_injective h
       simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e3
       exact e3.1.symm)
    | (have e3 := Result.ok_injective h; simp at e3; done)
    | (obtain ⟨h1, -⟩ := h; exact h1.symm)
    | (obtain ⟨h1, -⟩ := h; subst h1; simp [alloc.vec.Vec.len]; done)
    | (obtain ⟨-, h1, -⟩ := h; exact h1.symm)

/-! ## `MOVES-ENC` -/

theorem decode_nil : decodeX86 [] = none := by rfl

theorem branchRead_len {text : List Std.U8} {pc : Nat} {op : mach.MachOp} {len : Nat}
    {fi : Std.Usize} {pre post : List (Std.U32 × Std.U32 × Std.U32 × Std.U8)}
    (h : VerifyBranchX86.BranchRead text pc op len fi pre post) : len ≠ 0 := by
  obtain ⟨cc, l, opc, dbs, disp, field, width, -, -, hd, hl, -⟩ := h
  intro h0
  rw [h0] at hl
  have hnil : opc ++ dbs = [] := List.eq_nil_of_length_eq_zero hl.symm
  rw [hnil] at hd
  cases hd with
  | rel32 hd => rw [List.map_nil, decode_nil] at hd; cases hd
  | rel8 hd => rw [List.map_nil, decode_nil] at hd; cases hd

/-- **`MOVES-ENC` on x86-64** from an accepted layout of the narrow kinds: a non-label op that is
not a zero frame op moves `encAddr`. -/
theorem movesEnc_of_layout {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : VerifyLocalX86.NarrowWit prog wit)
    (hk : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat) (st : encode.verify.Step),
      wit.steps.val[i]? = some v → v.val[j]? = some st →
      st.kind = encode.verify.STEP_OP ∨ st.kind = encode.verify.STEP_PRIM ∨
        st.kind = encode.verify.STEP_RT ∨ st.kind = encode.verify.STEP_GROW_CALL)
    (hrt : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step) y sp, prog.functions.val[i]? = some f → wit.steps.val[i]? = some v →
      v.val[j]? = some st → f.ops.val[st.first.val]? = some (.CallRt y sp) →
      st.kind = encode.verify.STEP_RT)
    (hgr : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step) fr, prog.functions.val[i]? = some f → wit.steps.val[i]? = some v →
      v.val[j]? = some st → f.ops.val[st.first.val]? = some (.GrowStack fr) →
      st.kind = encode.verify.STEP_GROW_CALL)
    (hmask : ∀ (i : Nat) (f : mach.PhysMachFunction), prog.functions.val[i]? = some f →
      f.saved_csr_mask.val < 8)
    (hfr : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (fr : Std.U32),
      prog.functions.val[i]? = some f →
      (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) →
      fr.val < 2 ^ 31) :
    ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp),
      prog.functions.val[i]? = some f → f.ops.val[k]? = some op → (∀ l, op ≠ .Label l) →
      (∀ fr, op = .FrameEnter fr ∨ op = .FrameExit fr → fr.val ≠ 0) →
      encAddr out addrs i (k + 1) ≠ encAddr out addrs i k := by
  obtain ⟨pre, Ws, Cs, H⟩ := VerifyLocalX86.layout_ops ht h hw
  have htext := VerifyLocalX86.layout_text_len h
  intro i f k op hf hop hnl hfr0
  have hi : i < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨fi, rfl⟩ := VerifyLocalX86.fn_usize hi
  obtain ⟨-, henc, hops⟩ := H fi f hf
  have hk' : k < f.ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
  obtain ⟨v, st, pf, e, len, hv, hst, hfirst, hc, -, hprep, hej, hl, hcb, hbr⟩ := hops k op hop
  show VerifyLocalX86.encAddr out addrs fi.val (k + 1) ≠ VerifyLocalX86.encAddr out addrs fi.val k
  rw [henc (k + 1) (by omega), henc k (by omega), hl]
  suffices hlen : len.val ≠ 0 by omega
  have hop' : f.ops.val[st.first.val]? = some op := by rw [hfirst]; exact hop
  cases e with
  | none =>
    obtain ⟨w0, w1, hbl⟩ := hbr rfl
    obtain ⟨f', op', -, -, hrd⟩ := VerifyBranchLayoutX86.x86_branch_len_read hbl
    exact branchRead_len hrd
  | some x =>
    obtain ⟨w0, w1, hcb'⟩ := hcb x rfl
    rw [(check_bytes_len htext hcb').1]
    rw [ht] at hprep
    obtain ⟨o, s0, r0, s0', r0', ho, hstep⟩ := VerifyLocalX86.prep_step hf hprep hv hst
    rw [hej, Option.some.injEq] at ho
    subst ho
    obtain ⟨sites1, hex⟩ := prepare_some (hw.out_none _ v k st hv hst) hstep
    obtain ⟨em0, em, _, _, _, _, hrule, hm0, hb0, hbytes⟩ :=
      expect_x86_bytes (VerifyLocalX86.NarrowWit.count_one hw _ v k st hv hst) hop' hnl hex
    have hg := rule_grows hop' hfr0
      (fun fr hfo => hfr _ f st.first.val fr hf (by rcases hfo with rfl | rfl <;> simp [hop']))
      hnl (by rw [hm0]; exact hmask _ f hf) (by have := U32.max_eq; omega)
      (hk _ v k st hv hst) (fun y sp he => hrt _ f v k st y sp hf hv hst (he ▸ hop'))
      (fun fr he => hgr _ f v k st fr hf hv hst (he ▸ hop')) hrule
    omega

/-- **`MOVES-ENC` at a certified instance** (K2's `nativeMachEv_x86`'s `movesEnc` input premise of
`x86OpFacts_of_certified`): `P`'s ops are `mp`'s and its op addresses ENC-IN's. -/
theorem movesEnc_of_certified {mp : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets} {P : MachEv.Prog}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified mp out w = ok (.Ok (reds, addrs, rets)))
    (hfuncs : P.funcs = mp.functions.val.map (·.ops.val))
    (haddr : ∀ g k, opAddrOf P g k = encAddr out addrs g k)
    (hmask : ∀ (i : Nat) (f : mach.PhysMachFunction), mp.functions.val[i]? = some f →
      f.saved_csr_mask.val < 8)
    (hfr : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (fr : Std.U32),
      mp.functions.val[i]? = some f →
      (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) →
      fr.val < 2 ^ 31) :
    MovesEnc (opAddrOf P) P := by
  obtain ⟨hcs, hl⟩ := EncodeVerify.Certified.verify_certified_narrowKinds mp out w _ h
  have hok := EncodeVerify.Certified.verify_certified_opKinds mp out w _ h
  have hw := EncInX86.narrowWit_of_certified h
  have M := movesEnc_of_layout ht hl hw
    (fun _ v _ st hv hst => (hcs v (List.mem_of_getElem? hv) st (List.mem_of_getElem? hst)).1)
    hok.2.2.1 hok.2.2.2.2.2 hmask hfr
  intro g ops k op hops hop hnl hfr0
  rw [hfuncs, List.getElem?_map] at hops
  cases hg : mp.functions.val[g]? with
  | none => rw [hg] at hops; cases hops
  | some fn =>
    rw [hg] at hops
    cases hops
    rw [haddr, haddr]
    exact M g fn k op hg hop hnl hfr0

end BeamcProofs.Top.MovesEncX86

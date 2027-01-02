import BeamcProofs.CertCheck.SegprodTrace
import BeamcProofs.CertCheck.SegprodGcStub
import BeamcProofs.RouteB.E2.RtRow

/-!
# E2 `SegSound`, layer 1b: the producer's arena only grows (P4)
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-! ## The arena only grows

`Grows ar ar'` (`AddSound.Grows`: `ar`'s nodes are a prefix of `ar'`'s, overflow stays). Every
arena operation the producer uses (`intern`, `imm`, `add`, `alu`, `shift` and the producer's
helpers built on them) grows the arena, so every `one_op` call does. -/

abbrev Grows := BeamcProofs.CertCheck.AddSound.Grows

theorem Grows.refl (a : XA) : Grows a a := ⟨List.prefix_refl _, id⟩

theorem Grows.trans {a b c : XA} (h1 : Grows a b) (h2 : Grows b c) : Grows a c :=
  ⟨h1.1.trans h2.1, fun h => h2.2 (h1.2 h)⟩

theorem intern_grows' {ar ar' : XA} {n : BeamcCore.Opt.ssa_sym.sym.Node} {id : U32}
    (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar')) : Grows ar ar' :=
  BeamcProofs.CertCheck.AddSound.intern_grows h

theorem imm_grows' {ar ar' : XA} {c : U64} {id : U32}
    (h : ssa_sym.sym.Arena.imm ar c = ok (id, ar')) : Grows ar ar' :=
  BeamcProofs.CertCheck.AddSound.imm_grows h

theorem add_grows {ar ar' : XA} {a b r : U32} {neg : Bool}
    (h : ssa_sym.sym.Arena.add ar a b neg = ok (r, ar')) : Grows ar ar' := by
  have := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) h
  exact ⟨this.1, this.2.1⟩

theorem alu_grows {ar ar' : XA} {op : beamc_core.mach.AluOp} {a b r : U32}
    (h : ssa_sym.sym.Arena.alu ar op a b = ok (r, ar')) : Grows ar ar' :=
  (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := fun _ => 0) h).1

theorem reg_grows {p : mach_verify.segprod.Prod} {ar ar' : XA} {r : U8} {sp : I64} {v : U32}
    (h : mach_verify.segprod.reg p ar r sp = ok (v, ar')) : Grows ar ar' :=
  (BeamcProofs.CertCheck.SegprodSound.reg_writes h).1

theorem addr_grows {p : mach_verify.segprod.Prod} {ar ar' : XA} {base : U8} {off : I32} {sp : I64}
    {x : U32} (h : mach_verify.segprod.addr p ar base off sp = ok (x, ar')) : Grows ar ar' :=
  (BeamcProofs.CertCheck.SegprodSound.addr_writes h).1

theorem sp_node_grows {ar ar' : XA} {delta : I64} {v : U32}
    (h : mach_verify.segprod.sp_node ar delta = ok (v, ar')) : Grows ar ar' :=
  (BeamcProofs.CertCheck.SegprodSound.sp_node_at h).1

theorem gc_roots_grows {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {safepoint : U32} {sp : I64} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.gc_roots p mf ar safepoint sp = ok (roots, ar')) : Grows ar ar' :=
  (BeamcProofs.CertCheck.SegprodSound.gc_roots_spec h).1

/-- **`call_roots`** (a call's GC roots: the safepoint's, or none) only grows the arena. -/
theorem call_roots_grows {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {sp : I64} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.call_roots p mf ar pos sp = ok (roots, ar')) : Grows ar ar' := by
  unfold mach_verify.segprod.call_roots at h
  rw [bind_eq_ok] at h
  obtain ⟨safe, -, h⟩ := h
  split at h
  · rw [bind_eq_ok] at h
    obtain ⟨b, -, h⟩ := h
    split at h
    · cases Result.ok_injective h
      exact Grows.refl _
    · rw [bind_eq_ok] at h
      obtain ⟨_, -, h⟩ := h
      cases Result.ok_injective h
      exact Grows.refl _
  · exact gc_roots_grows h

/-- A producer loop whose state and result start with the arena grows it. -/
theorem loop_grows {σ τ : Type} {body : XA × σ → Result (ControlFlow (XA × σ) (XA × τ))}
    (hc : ∀ x x', body x = ok (cont x') → Grows x.1 x'.1)
    (hd : ∀ x y, body x = ok (done y) → Grows x.1 y.1)
    {x : XA × σ} {y : XA × τ} (h : loop body x = ok y) : Grows x.1 y.1 :=
  BeamcProofs.Opt.Escape.loop_success body (fun z => Grows x.1 z.1) (fun z => Grows x.1 z.1)
    (fun a a' ha hb => ha.trans (hc a a' hb)) (fun a b ha hb => ha.trans (hd a b hb)) x y
    (Grows.refl _) h

/-- **`stub_gc_roots`** (a cold stub's `Gc` roots) only grows the arena. -/
theorem stub_gc_roots_grows {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {s : I64} {stub : mach_verify.segprod.Stub} {rr roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.stub_gc_roots mf ar s stub rr = ok (roots, ar')) : Grows ar ar' := by
  unfold mach_verify.segprod.stub_gc_roots at h
  obtain ⟨⟨more, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rs, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  exact (BeamcProofs.CertCheck.SegprodGcStub.stub_row_roots_spec h1).1

/-- **`stub_roots`** (a cold stub's `Gc` roots, `NONE` or a safepoint) only grows the arena. -/
theorem stub_roots_grows {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {s : I64} {stub : mach_verify.segprod.Stub} {rr roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.stub_roots p mf ar s stub rr = ok (roots, ar')) : Grows ar ar' := by
  unfold mach_verify.segprod.stub_roots at h
  split at h
  · exact gc_roots_grows h
  · exact stub_gc_roots_grows h

syntax "gstep0" : tactic
syntax "gtail0" : tactic
syntax "grows_auto0" : tactic
syntax "gstep1" : tactic
syntax "gtail1" : tactic
syntax "grows_auto1" : tactic
syntax "gstep2" : tactic
syntax "gtail2" : tactic
syntax "grows_auto2" : tactic
syntax "gstep3" : tactic
syntax "gtail3" : tactic
syntax "grows_auto3" : tactic
syntax "gstep4" : tactic
syntax "gtail4" : tactic
syntax "grows_auto4" : tactic

set_option hygiene false in
macro "g_leaf" : tactic => `(tactic| (
  first
    | (have e := Result.ok_injective h
       cases e
       done)
    | (have e := Result.ok_injective h
       try simp only [Prod.mk.injEq, ControlFlow.cont.injEq, ControlFlow.done.injEq] at e
       repeat' (obtain ⟨e1, e⟩ := e; try subst e1)
       try subst e
       try dsimp only
       first
         | exact Grows.refl _
         | assumption)))

set_option hygiene false in
macro_rules | `(tactic| gstep0) => `(tactic| (
  first
    | refine (intern_grows' hx).trans ?_
    | refine (imm_grows' hx).trans ?_
    | refine (add_grows hx).trans ?_
    | refine (alu_grows hx).trans ?_
    | refine (reg_grows hx).trans ?_
    | refine (addr_grows hx).trans ?_
    | refine (sp_node_grows hx).trans ?_
    | refine (gc_roots_grows hx).trans ?_
    | refine (call_roots_grows hx).trans ?_
    | refine (stub_gc_roots_grows hx).trans ?_
    | refine (stub_roots_grows hx).trans ?_
    | (refine Grows.trans (b := x.1) ?_ ?_
       · have h := hx
         clear hx
         split at h <;> grows_auto0
       )
    | skip))

set_option hygiene false in
macro_rules | `(tactic| gtail0) => `(tactic| (
  first
    | exact intern_grows' h
    | exact imm_grows' h
    | exact add_grows h
    | exact alu_grows h
    | exact reg_grows h
    | exact addr_grows h
    | exact sp_node_grows h
    | exact gc_roots_grows h
    | exact call_roots_grows h))

set_option hygiene false in
macro_rules | `(tactic| grows_auto0) => `(tactic| (
  repeat' (first
    | g_leaf
    | gtail0
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h2⟩ := h
       try simp only [uncurry_eq] at h2
       gstep0
       have h := h2
       clear h2)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option hygiene false in
macro_rules | `(tactic| gstep1) => `(tactic| (
  first
    | refine (intern_grows' hx).trans ?_
    | refine (imm_grows' hx).trans ?_
    | refine (add_grows hx).trans ?_
    | refine (alu_grows hx).trans ?_
    | refine (reg_grows hx).trans ?_
    | refine (addr_grows hx).trans ?_
    | refine (sp_node_grows hx).trans ?_
    | refine (gc_roots_grows hx).trans ?_
    | refine (call_roots_grows hx).trans ?_
    | refine (stub_gc_roots_grows hx).trans ?_
    | refine (stub_roots_grows hx).trans ?_
    | refine (shift_grows hx).trans ?_
    | refine (flags_of_grows hx).trans ?_
    | refine (xreg_word_grows hx).trans ?_
    | refine (call_clobbers_grows hx).trans ?_
    | refine (call_clobbers_pinned_kept_grows hx).trans ?_
    | refine (float_un_grows hx).trans ?_
    | refine (one_op_loop_grows hx).trans ?_
    | refine (frame_exit_writes_grows hx).trans ?_
    | (refine Grows.trans (b := x.1) ?_ ?_
       · have h := hx
         clear hx
         split at h <;> grows_auto1
       )
    | skip))

set_option hygiene false in
macro_rules | `(tactic| gtail1) => `(tactic| (
  first
    | exact intern_grows' h
    | exact imm_grows' h
    | exact add_grows h
    | exact alu_grows h
    | exact reg_grows h
    | exact addr_grows h
    | exact sp_node_grows h
    | exact gc_roots_grows h
    | exact call_roots_grows h
    | exact shift_grows h
    | exact flags_of_grows h
    | exact xreg_word_grows h
    | exact call_clobbers_grows h
    | exact call_clobbers_pinned_kept_grows h
    | exact float_un_grows h
    | exact one_op_loop_grows h
    | exact frame_exit_writes_grows h))

set_option hygiene false in
macro_rules | `(tactic| grows_auto1) => `(tactic| (
  repeat' (first
    | g_leaf
    | gtail1
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h2⟩ := h
       try simp only [uncurry_eq] at h2
       gstep1
       have h := h2
       clear h2)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option hygiene false in
macro_rules | `(tactic| gstep2) => `(tactic| (
  first
    | refine (intern_grows' hx).trans ?_
    | refine (imm_grows' hx).trans ?_
    | refine (add_grows hx).trans ?_
    | refine (alu_grows hx).trans ?_
    | refine (reg_grows hx).trans ?_
    | refine (addr_grows hx).trans ?_
    | refine (sp_node_grows hx).trans ?_
    | refine (gc_roots_grows hx).trans ?_
    | refine (call_roots_grows hx).trans ?_
    | refine (stub_gc_roots_grows hx).trans ?_
    | refine (stub_roots_grows hx).trans ?_
    | refine (shift_grows hx).trans ?_
    | refine (flags_of_grows hx).trans ?_
    | refine (xreg_word_grows hx).trans ?_
    | refine (call_clobbers_grows hx).trans ?_
    | refine (call_clobbers_pinned_kept_grows hx).trans ?_
    | refine (float_un_grows hx).trans ?_
    | refine (one_op_loop_grows hx).trans ?_
    | refine (frame_exit_writes_grows hx).trans ?_
    | refine (xreg_words_loop_grows hx).trans ?_
    | refine (arg_words_loop_grows hx).trans ?_
    | refine (ret_words_loop_grows hx).trans ?_
    | refine (call_bif_direct_loop_grows hx).trans ?_
    | (refine Grows.trans (b := x.1) ?_ ?_
       · have h := hx
         clear hx
         split at h <;> grows_auto2
       )
    | skip))

set_option hygiene false in
macro_rules | `(tactic| gtail2) => `(tactic| (
  first
    | exact intern_grows' h
    | exact imm_grows' h
    | exact add_grows h
    | exact alu_grows h
    | exact reg_grows h
    | exact addr_grows h
    | exact sp_node_grows h
    | exact gc_roots_grows h
    | exact call_roots_grows h
    | exact shift_grows h
    | exact flags_of_grows h
    | exact xreg_word_grows h
    | exact call_clobbers_grows h
    | exact call_clobbers_pinned_kept_grows h
    | exact float_un_grows h
    | exact one_op_loop_grows h
    | exact frame_exit_writes_grows h
    | exact xreg_words_loop_grows h
    | exact arg_words_loop_grows h
    | exact ret_words_loop_grows h
    | exact call_bif_direct_loop_grows h))

set_option hygiene false in
macro_rules | `(tactic| grows_auto2) => `(tactic| (
  repeat' (first
    | g_leaf
    | gtail2
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h2⟩ := h
       try simp only [uncurry_eq] at h2
       gstep2
       have h := h2
       clear h2)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option hygiene false in
macro_rules | `(tactic| gstep3) => `(tactic| (
  first
    | refine (intern_grows' hx).trans ?_
    | refine (imm_grows' hx).trans ?_
    | refine (add_grows hx).trans ?_
    | refine (alu_grows hx).trans ?_
    | refine (reg_grows hx).trans ?_
    | refine (addr_grows hx).trans ?_
    | refine (sp_node_grows hx).trans ?_
    | refine (gc_roots_grows hx).trans ?_
    | refine (call_roots_grows hx).trans ?_
    | refine (stub_gc_roots_grows hx).trans ?_
    | refine (stub_roots_grows hx).trans ?_
    | refine (shift_grows hx).trans ?_
    | refine (flags_of_grows hx).trans ?_
    | refine (xreg_word_grows hx).trans ?_
    | refine (call_clobbers_grows hx).trans ?_
    | refine (call_clobbers_pinned_kept_grows hx).trans ?_
    | refine (float_un_grows hx).trans ?_
    | refine (one_op_loop_grows hx).trans ?_
    | refine (frame_exit_writes_grows hx).trans ?_
    | refine (xreg_words_loop_grows hx).trans ?_
    | refine (arg_words_loop_grows hx).trans ?_
    | refine (ret_words_loop_grows hx).trans ?_
    | refine (call_bif_direct_loop_grows hx).trans ?_
    | refine (xreg_words_grows hx).trans ?_
    | refine (arg_words_grows hx).trans ?_
    | refine (ret_words_grows hx).trans ?_
    | refine (call_bif_direct_grows hx).trans ?_
    | (refine Grows.trans (b := x.1) ?_ ?_
       · have h := hx
         clear hx
         split at h <;> grows_auto3
       )
    | skip))

set_option hygiene false in
macro_rules | `(tactic| gtail3) => `(tactic| (
  first
    | exact intern_grows' h
    | exact imm_grows' h
    | exact add_grows h
    | exact alu_grows h
    | exact reg_grows h
    | exact addr_grows h
    | exact sp_node_grows h
    | exact gc_roots_grows h
    | exact call_roots_grows h
    | exact shift_grows h
    | exact flags_of_grows h
    | exact xreg_word_grows h
    | exact call_clobbers_grows h
    | exact call_clobbers_pinned_kept_grows h
    | exact float_un_grows h
    | exact one_op_loop_grows h
    | exact frame_exit_writes_grows h
    | exact xreg_words_loop_grows h
    | exact arg_words_loop_grows h
    | exact ret_words_loop_grows h
    | exact call_bif_direct_loop_grows h
    | exact xreg_words_grows h
    | exact arg_words_grows h
    | exact ret_words_grows h
    | exact call_bif_direct_grows h))

set_option hygiene false in
macro_rules | `(tactic| grows_auto3) => `(tactic| (
  repeat' (first
    | g_leaf
    | gtail3
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h2⟩ := h
       try simp only [uncurry_eq] at h2
       gstep3
       have h := h2
       clear h2)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option hygiene false in
macro_rules | `(tactic| gstep4) => `(tactic| (
  first
    | refine (intern_grows' hx).trans ?_
    | refine (imm_grows' hx).trans ?_
    | refine (add_grows hx).trans ?_
    | refine (alu_grows hx).trans ?_
    | refine (reg_grows hx).trans ?_
    | refine (addr_grows hx).trans ?_
    | refine (sp_node_grows hx).trans ?_
    | refine (gc_roots_grows hx).trans ?_
    | refine (call_roots_grows hx).trans ?_
    | refine (stub_gc_roots_grows hx).trans ?_
    | refine (stub_roots_grows hx).trans ?_
    | refine (shift_grows hx).trans ?_
    | refine (flags_of_grows hx).trans ?_
    | refine (xreg_word_grows hx).trans ?_
    | refine (call_clobbers_grows hx).trans ?_
    | refine (call_clobbers_pinned_kept_grows hx).trans ?_
    | refine (float_un_grows hx).trans ?_
    | refine (one_op_loop_grows hx).trans ?_
    | refine (frame_exit_writes_grows hx).trans ?_
    | refine (xreg_words_loop_grows hx).trans ?_
    | refine (arg_words_loop_grows hx).trans ?_
    | refine (ret_words_loop_grows hx).trans ?_
    | refine (call_bif_direct_loop_grows hx).trans ?_
    | refine (xreg_words_grows hx).trans ?_
    | refine (arg_words_grows hx).trans ?_
    | refine (ret_words_grows hx).trans ?_
    | refine (call_bif_direct_grows hx).trans ?_
    | refine (jcc_grows hx).trans ?_
    | refine (rt_row_call_grows hx).trans ?_
    | refine (apply_words_grows hx).trans ?_
    | (refine Grows.trans (b := x.1) ?_ ?_
       · have h := hx
         clear hx
         split at h <;> grows_auto4
       )
    | skip))

set_option hygiene false in
macro_rules | `(tactic| gtail4) => `(tactic| (
  first
    | exact intern_grows' h
    | exact imm_grows' h
    | exact add_grows h
    | exact alu_grows h
    | exact reg_grows h
    | exact addr_grows h
    | exact sp_node_grows h
    | exact gc_roots_grows h
    | exact call_roots_grows h
    | exact shift_grows h
    | exact flags_of_grows h
    | exact xreg_word_grows h
    | exact call_clobbers_grows h
    | exact call_clobbers_pinned_kept_grows h
    | exact float_un_grows h
    | exact one_op_loop_grows h
    | exact frame_exit_writes_grows h
    | exact xreg_words_loop_grows h
    | exact arg_words_loop_grows h
    | exact ret_words_loop_grows h
    | exact call_bif_direct_loop_grows h
    | exact xreg_words_grows h
    | exact arg_words_grows h
    | exact ret_words_grows h
    | exact call_bif_direct_grows h
    | exact jcc_grows h
    | exact rt_row_call_grows' h))

set_option hygiene false in
macro_rules | `(tactic| grows_auto4) => `(tactic| (
  repeat' (first
    | g_leaf
    | gtail4
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h2⟩ := h
       try simp only [uncurry_eq] at h2
       gstep4
       have h := h2
       clear h2)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)
    | (simp only at h)
    | (dsimp only at h))))

set_option maxHeartbeats 1000000 in
theorem shift_grows {ar ar' : XA} {op : beamc_core.mach.ShiftOp} {a : U32} {amt : U8} {r : U32}
    (h : ssa_sym.sym.Arena.shift ar op a amt = ok (r, ar')) : Grows ar ar' := by
  unfold ssa_sym.sym.Arena.shift at h
  grows_auto0

set_option maxHeartbeats 1000000 in
theorem flags_of_grows {ar ar' : XA} {op : beamc_core.mach.AluOp} {a b res fl : U32}
    (h : mach_verify.segprod.flags_of ar op a b res = ok (fl, ar')) : Grows ar ar' := by
  unfold mach_verify.segprod.flags_of at h
  cases op <;> (simp only at h) <;> grows_auto0

set_option maxHeartbeats 1000000 in
theorem xreg_word_grows {ar ar' : XA} {i : Usize} {w : U32}
    (h : mach_verify.segprod.xreg_word ar i = ok (w, ar')) : Grows ar ar' := by
  unfold mach_verify.segprod.xreg_word at h
  grows_auto0

set_option maxHeartbeats 1000000 in
theorem xreg_words_loop_grows {ar : XA} {n : U32} {out : alloc.vec.Vec U32} {i : Usize} {ar' : XA} {out' : alloc.vec.Vec U32}
    (h : mach_verify.segprod.xreg_words_loop ar n out i = ok (ar', out')) : Grows ar ar' := by
  unfold mach_verify.segprod.xreg_words_loop at h
  refine loop_grows (body := fun x => mach_verify.segprod.xreg_words_loop.body n x.1 x.2.1 x.2.2) ?_ ?_ h
  · intro x x' hb
    have h := hb
    clear hb
    unfold mach_verify.segprod.xreg_words_loop.body at h
    grows_auto1
  · intro x y hb
    have h := hb
    clear hb
    unfold mach_verify.segprod.xreg_words_loop.body at h
    grows_auto1

set_option maxHeartbeats 1000000 in
theorem xreg_words_grows {ar ar' : XA} {n : U32} {r : core.result.Result (alloc.vec.Vec U32) U16}
    (h : mach_verify.segprod.xreg_words ar n = ok (r, ar')) : Grows ar ar' := by
  unfold mach_verify.segprod.xreg_words at h
  grows_auto2

set_option maxHeartbeats 1000000 in
theorem arg_words_loop_grows {ar : XA} {v : alloc.vec.Vec U8} {v1 : alloc.vec.Vec U8} {v2 : alloc.vec.Vec U8} {v3 : alloc.vec.Vec U8} {i : U8} {i1 : U8} {i2 : U8} {i3 : U8} {i4 : U8} {i5 : U8} {i6 : U8} {i7 : U8} {i8 : U8} {v4 : alloc.vec.Vec Usize} {v5 : alloc.vec.Vec U32} {o : Option U32} {v6 : alloc.vec.Vec opt_verify.seg.SymStep} {v7 : alloc.vec.Vec (U32 × opt_verify.seg.SegEnd)} {o1 : Option (U32 × U32 × U32)} {rp lc : Usize} {v8 : alloc.vec.Vec U32} {n : U32} {sp : I64} {out : alloc.vec.Vec U32} {i9 : Usize} {ar' : XA} {out' : alloc.vec.Vec U32}
    (h : mach_verify.segprod.arg_words_loop v v1 v2 v3 i i1 i2 i3 i4 i5 i6 i7 i8 v4 v5 o v6 v7 o1 rp lc v8 ar n sp out i9 = ok (ar', out')) : Grows ar ar' := by
  unfold mach_verify.segprod.arg_words_loop at h
  refine loop_grows (body := fun x => mach_verify.segprod.arg_words_loop.body v v1 v2 v3 i i1 i2 i3 i4 i5 i6 i7 i8 v4 v5 o v6 v7 o1 rp lc v8 n sp x.1 x.2.1 x.2.2) ?_ ?_ h
  · intro x x' hb
    have h := hb
    clear hb
    unfold mach_verify.segprod.arg_words_loop.body at h
    grows_auto1
  · intro x y hb
    have h := hb
    clear hb
    unfold mach_verify.segprod.arg_words_loop.body at h
    grows_auto1

set_option maxHeartbeats 1000000 in
theorem ret_words_loop_grows {ar : XA} {v : alloc.vec.Vec U8} {v1 : alloc.vec.Vec U8} {v2 : alloc.vec.Vec U8} {v3 : alloc.vec.Vec U8} {i : U8} {i1 : U8} {i2 : U8} {i3 : U8} {i4 : U8} {i5 : U8} {i6 : U8} {i7 : U8} {i8 : U8} {v4 : alloc.vec.Vec Usize} {v5 : alloc.vec.Vec U32} {o : Option U32} {v6 : alloc.vec.Vec opt_verify.seg.SymStep} {v7 : alloc.vec.Vec (U32 × opt_verify.seg.SegEnd)} {o1 : Option (U32 × U32 × U32)} {rp lc : Usize} {v8 : alloc.vec.Vec U32} {n : U32} {sp : I64} {out : alloc.vec.Vec U32} {i9 : Usize} {ar' : XA} {out' : alloc.vec.Vec U32}
    (h : mach_verify.segprod.ret_words_loop v v1 v2 v3 i i1 i2 i3 i4 i5 i6 i7 i8 v4 v5 o v6 v7 o1 rp lc v8 ar n sp out i9 = ok (ar', out')) : Grows ar ar' := by
  unfold mach_verify.segprod.ret_words_loop at h
  refine loop_grows (body := fun x => mach_verify.segprod.ret_words_loop.body v v1 v2 v3 i i1 i2 i3 i4 i5 i6 i7 i8 v4 v5 o v6 v7 o1 rp lc v8 n sp x.1 x.2.1 x.2.2) ?_ ?_ h
  · intro x x' hb
    have h := hb
    clear hb
    unfold mach_verify.segprod.ret_words_loop.body at h
    grows_auto1
  · intro x y hb
    have h := hb
    clear hb
    unfold mach_verify.segprod.ret_words_loop.body at h
    grows_auto1

set_option maxHeartbeats 1000000 in
theorem call_bif_direct_loop_grows {ar : XA} {v : alloc.vec.Vec U8} {v1 : alloc.vec.Vec U8} {v2 : alloc.vec.Vec U8} {v3 : alloc.vec.Vec U8} {i : U8} {i1 : U8} {i2 : U8} {i3 : U8} {i4 : U8} {i5 : U8} {i6 : U8} {i7 : U8} {i8 : U8} {v4 : alloc.vec.Vec Usize} {v5 : alloc.vec.Vec U32} {o : Option U32} {v6 : alloc.vec.Vec opt_verify.seg.SymStep} {v7 : alloc.vec.Vec (U32 × opt_verify.seg.SegEnd)} {o1 : Option (U32 × U32 × U32)} {rp lc : Usize} {v8 : alloc.vec.Vec U32} {s : I64} {n : U8} {args : alloc.vec.Vec U32} {j : Usize} {ar' : XA} {out' : alloc.vec.Vec U32}
    (h : mach_verify.segprod.call_bif_direct_loop v v1 v2 v3 i i1 i2 i3 i4 i5 i6 i7 i8 v4 v5 o v6 v7 o1 rp lc v8 ar s n args j = ok (ar', out')) : Grows ar ar' := by
  unfold mach_verify.segprod.call_bif_direct_loop at h
  refine loop_grows (body := fun x => mach_verify.segprod.call_bif_direct_loop.body v v1 v2 v3 i i1 i2 i3 i4 i5 i6 i7 i8 v4 v5 o v6 v7 o1 rp lc v8 s n x.1 x.2.1 x.2.2) ?_ ?_ h
  · intro x x' hb
    have h := hb
    clear hb
    unfold mach_verify.segprod.call_bif_direct_loop.body at h
    grows_auto1
  · intro x y hb
    have h := hb
    clear hb
    unfold mach_verify.segprod.call_bif_direct_loop.body at h
    grows_auto1

theorem one_op_loop_grows {ar : XA} {s f : I64} {ws : alloc.vec.Vec opt_verify.seg.Write} {saved : alloc.vec.Vec U32} {n w : I64} {ar' : XA} {out' : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op_loop ar s f ws saved n w = ok (ar', out')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op_loop at h
  refine loop_grows (body := fun x => mach_verify.segprod.one_op_loop.body s f saved n x.1 x.2.1 x.2.2) ?_ ?_ h
  · intro x x' hb
    have h := hb
    clear hb
    unfold mach_verify.segprod.one_op_loop.body at h
    grows_auto0
  · intro x y hb
    have h := hb
    clear hb
    unfold mach_verify.segprod.one_op_loop.body at h
    grows_auto0

theorem frame_exit_writes_loop_grows {ar : XA} {s f : I64} {saved : alloc.vec.Vec U32} {n : I64}
    {ws : alloc.vec.Vec opt_verify.seg.Write} {k : I64} {ar' : XA} {out' : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.frame_exit_writes_loop ar s f saved n ws k = ok (out', ar')) : Grows ar ar' := by
  unfold mach_verify.segprod.frame_exit_writes_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun x => mach_verify.segprod.frame_exit_writes_loop.body s f saved n x.1 x.2.1 x.2.2)
    (fun z => Grows ar z.1) (fun z => Grows ar z.2) ?_ ?_ (ar, ws, k) (out', ar') (Grows.refl _) h
  · intro x x' hx hb
    refine hx.trans ?_
    have h := hb
    clear hb
    unfold mach_verify.segprod.frame_exit_writes_loop.body at h
    grows_auto0
  · intro x y hx hb
    refine hx.trans ?_
    have h := hb
    clear hb
    unfold mach_verify.segprod.frame_exit_writes_loop.body at h
    grows_auto0

/-- **`frame_exit_writes`** (`FrameExit`'s reloads) only grows the arena. -/
theorem frame_exit_writes_grows {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar : XA} {s f : I64}
    {ws : alloc.vec.Vec opt_verify.seg.Write} {ar' : XA}
    (h : mach_verify.segprod.frame_exit_writes mf ar s f = ok (ws, ar')) : Grows ar ar' := by
  unfold mach_verify.segprod.frame_exit_writes at h
  iterate 6 (try (rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h))
  exact frame_exit_writes_loop_grows h

set_option maxHeartbeats 1000000 in
theorem arg_words_grows {p : mach_verify.segprod.Prod} {ar ar' : XA} {n : U32} {sp : I64}
    {r : core.result.Result (alloc.vec.Vec U32) U16}
    (h : mach_verify.segprod.arg_words p ar n sp = ok (r, ar')) : Grows ar ar' := by
  unfold mach_verify.segprod.arg_words at h
  grows_auto2

set_option maxHeartbeats 1000000 in
theorem ret_words_grows {p : mach_verify.segprod.Prod} {ar ar' : XA} {n : U32} {sp : I64}
    {r : core.result.Result (alloc.vec.Vec U32) U16}
    (h : mach_verify.segprod.ret_words p ar n sp = ok (r, ar')) : Grows ar ar' := by
  unfold mach_verify.segprod.ret_words at h
  grows_auto2

set_option maxHeartbeats 1000000 in
theorem call_clobbers_grows {p : mach_verify.segprod.Prod} {ar ar' : XA} {rets : Slice U32}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.call_clobbers p ar rets = ok (ws, ar')) : Grows ar ar' := by
  unfold mach_verify.segprod.call_clobbers at h
  grows_auto0

/-- `call_clobbers_pinned_kept` (T13 `BifCmp`'s clobbers, pinned registers kept) only interns one
placeholder. -/
theorem call_clobbers_pinned_kept_grows {p : mach_verify.segprod.Prod} {ar ar' : XA} {rets : Slice U32}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.call_clobbers_pinned_kept p ar rets = ok (ws, ar')) : Grows ar ar' := by
  unfold mach_verify.segprod.call_clobbers_pinned_kept at h
  grows_auto0

set_option maxHeartbeats 1000000 in
theorem call_bif_direct_grows {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {atoms : Slice String} {ar ar' : XA} {pos : Usize} {s : I64}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.call_bif_direct p mf atoms ar pos s = ok (r, ar')) : Grows ar ar' := by
  unfold mach_verify.segprod.call_bif_direct at h
  grows_auto2

theorem xreg_words_grows_x {ar : XA} {n : U32}
    {y : core.result.Result (alloc.vec.Vec U32) U16 × XA}
    (h : mach_verify.segprod.xreg_words ar n = ok y) : Grows ar y.2 := by
  obtain ⟨_, _⟩ := y; exact xreg_words_grows h

theorem call_clobbers_grows_x {p : mach_verify.segprod.Prod} {ar : XA} {rets : Slice U32}
    {y : alloc.vec.Vec opt_verify.seg.Write × XA}
    (h : mach_verify.segprod.call_clobbers p ar rets = ok y) : Grows ar y.2 := by
  obtain ⟨_, _⟩ := y; exact call_clobbers_grows h

theorem call_roots_grows_x {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : XA} {pos : Usize} {sp : I64} {y : alloc.vec.Vec opt_verify.seg.Loc × XA}
    (h : mach_verify.segprod.call_roots p mf ar pos sp = ok y) : Grows ar y.2 := by
  obtain ⟨_, _⟩ := y; exact call_roots_grows h

theorem xreg_results_loop_grows {ar : XA} {n c ph : U32} {out : alloc.vec.Vec opt_verify.seg.Write} {i : Usize}
    {y : alloc.vec.Vec opt_verify.seg.Write × XA}
    (h : mach_verify.segprod.xreg_results_loop ar n out c ph i = ok y) : Grows ar y.2 := by
  unfold mach_verify.segprod.xreg_results_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (x : XA × alloc.vec.Vec opt_verify.seg.Write × Usize) =>
      mach_verify.segprod.xreg_results_loop.body n c ph x.1 x.2.1 x.2.2)
    (fun z => Grows ar z.1) (fun z => Grows ar z.2) ?_ ?_ (ar, out, i) y (Grows.refl _) h
  · intro x x' hx hb
    refine hx.trans ?_
    have h := hb
    clear hb
    unfold mach_verify.segprod.xreg_results_loop.body at h
    grows_auto0
  · intro x z hx hb
    refine hx.trans ?_
    have h := hb
    clear hb
    unfold mach_verify.segprod.xreg_results_loop.body at h
    grows_auto0

/-- **`xreg_results`** (a primitive's result writes to the ctx x registers) only grows the arena. -/
theorem xreg_results_grows_x {ar : XA} {ws : alloc.vec.Vec opt_verify.seg.Write} {n : U32}
    {y : alloc.vec.Vec opt_verify.seg.Write × XA}
    (h : mach_verify.segprod.xreg_results ar ws n = ok y) : Grows ar y.2 := by
  unfold mach_verify.segprod.xreg_results at h
  obtain ⟨⟨c, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨ph, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  exact (intern_grows' h1).trans ((imm_grows' h2).trans (xreg_results_loop_grows h))

set_option maxHeartbeats 1000000 in
/-- **`prim_query_call`** (#1750's `PrimDispatch` row, an admitted primitive's barrier) only grows the
arena: like `rt_row_call`'s `Fresh` arm, through `xreg_words`, `call_clobbers`, `xreg_results` and `call_roots`. -/
theorem prim_query_call_grows {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : XA} {pos : Usize} {s : I64} {row : mach_verify.linear.table.AdmittedPrim}
    {key : alloc.vec.Vec U64} {n : U32} {bo : Bool}
    {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.prim_query_call p mf ar pos s row key n bo = ok x) : Grows ar x.2 := by
  obtain ⟨r, ar'⟩ := x
  cases hres : row.result with
  | XRegs nr =>
    cases r with
    | Ok o =>
      obtain ⟨-, -, -, args, ar1, hx1, ws0, ar2, ws, ar3, roots, hcc, hxr, hcr, -⟩ :=
        BeamcProofs.RouteB.E2.prim_query_call_ok hres hx
      have g1 := xreg_words_grows_x hx1
      have g2 : Grows ar1 ar2 := by
        split at hcc <;> exact call_clobbers_grows hcc
      have g3 := xreg_results_grows_x hxr
      have g4 := call_roots_grows_x hcr
      exact g1.trans (g2.trans (g3.trans g4))
    | Err e =>
      unfold mach_verify.segprod.prim_query_call at hx
      rw [hres] at hx; dsimp only at hx
      repeat' (first
        | (rw [bind_eq_ok] at hx; obtain ⟨_, _, hx⟩ := hx)
        | (split at hx)
        | (simp only [uncurry_eq] at hx))
      all_goals first
        | (simp at hx; done)
        | (cases Result.ok_injective hx
           try have g1 := xreg_words_grows_x (by assumption)
           first | exact Grows.refl _ | exact g1)
  | XRegsTail =>
    cases r with
    | Ok o =>
      obtain ⟨-, -, -, -, nr, -, args, ar1, hx1, ws0, ar2, ws, ar3, roots, hcc, hxr, hcr, -⟩ :=
        BeamcProofs.RouteB.E2.prim_query_call_tail_ok hres hx
      have g1 := xreg_words_grows_x hx1
      have g2 : Grows ar1 ar2 := by
        split at hcc <;> exact call_clobbers_grows hcc
      have g3 := xreg_results_grows_x hxr
      have g4 := call_roots_grows_x hcr
      exact g1.trans (g2.trans (g3.trans g4))
    | Err e =>
      unfold mach_verify.segprod.prim_query_call at hx
      rw [hres] at hx; dsimp only at hx
      repeat' (first
        | (rw [bind_eq_ok] at hx; obtain ⟨_, _, hx⟩ := hx)
        | (split at hx)
        | (simp only [uncurry_eq] at hx))
      all_goals first
        | (simp at hx; done)
        | (cases Result.ok_injective hx
           try have g1 := xreg_words_grows_x (by assumption)
           first | exact Grows.refl _ | exact g1)
  | Query =>
    unfold mach_verify.segprod.prim_query_call at hx
    rw [hres] at hx; dsimp only at hx
    repeat' (first
      | (rw [bind_eq_ok] at hx; obtain ⟨_, _, hx⟩ := hx)
      | (split at hx)
      | (simp only [uncurry_eq] at hx))
    all_goals first
      | (simp at hx; done)
      | (cases Result.ok_injective hx
         try have g1 := xreg_words_grows_x (by assumption)
         try have g2 := call_clobbers_grows_x (by assumption)
         try have g3 := call_roots_grows_x (by assumption)
         first
           | exact Grows.refl _
           | exact g1.trans (g2.trans g3)
           | exact g1)

set_option maxHeartbeats 1000000 in
/-- **`arith_call`** (the slow path of a term `+` / `-` / `*`) only grows the arena: through `reg`,
`call_clobbers`, `call_roots` and `sp_node`. -/
theorem arith_call_grows {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar : XA} {pos : Usize} {s : I64} {row : BeamcCore.Verify.mach_verify.linear.table.RtEntry}
    {x : core.result.Result mach_verify.segprod.Op U16 × XA}
    (hx : mach_verify.segprod.arith_call p mf ar pos s row = ok x) : Grows ar x.2 := by
  obtain ⟨r, ar'⟩ := x
  cases r with
  | Ok o =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, h1, -, h2, h3, hbr, -⟩ :=
      BeamcProofs.RouteB.E2.arith_call_ok hx
    rcases hbr with ⟨-, -, hr⟩ | ⟨-, -, ⟨_, h4, -⟩, -⟩
    · exact (reg_grows h1).trans ((reg_grows h2).trans ((call_clobbers_grows h3).trans (call_roots_grows hr)))
    · exact (reg_grows h1).trans ((reg_grows h2).trans ((call_clobbers_grows h3).trans (sp_node_grows h4)))
  | Err e =>
    unfold mach_verify.segprod.arith_call at hx
    repeat' (first
      | (rw [bind_eq_ok] at hx; obtain ⟨_, _, hx⟩ := hx)
      | (split at hx)
      | (simp only [uncurry_eq] at hx))
    all_goals first
      | (cases Result.ok_injective hx; exact Grows.refl _)
      | (simp at hx; done)

set_option maxHeartbeats 2000000 in
/-- **`rt_row_call`** (#1771: `CallRt`'s runtime-row barrier) only grows the arena: its arena goes
through `xreg_words`, `call_clobbers` and `call_roots` only. Peeled by hand (as `rt_row_call_p`):
`grows_auto2` tries every producer lemma at every bind and runs out of heartbeats here. -/
theorem rt_row_call_grows {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {ar : XA} {pos : Usize} {s : I64} {sym : beamc_core.mach.RtSym}
    {x : core.result.Result mach_verify.segprod.Op U16 × mach_verify.segprod.Prod × XA}
    (hx : mach_verify.segprod.rt_row_call p mf sigs ar pos s sym = ok x) : Grows ar x.2.2 := by
  unfold mach_verify.segprod.rt_row_call at hx
  obtain ⟨nt, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  obtain ⟨o, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  cases o with
  | none => cases Result.ok_injective hx; exact Grows.refl _
  | some r =>
  dsimp only at hx
  obtain ⟨na, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  by_cases hbar : r.barrier = 0#u32
  · rw [if_pos hbar] at hx; cases Result.ok_injective hx; exact Grows.refl _
  rw [if_neg hbar] at hx
  by_cases hsus : r.suspends = true
  · rw [if_pos hsus] at hx
    obtain ⟨b, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    by_cases hb : b = true
    · rw [if_pos hb] at hx; cases Result.ok_injective hx; exact Grows.refl _
    rw [if_neg hb] at hx
    by_cases hna0 : na = 0#usize
    · rw [if_pos hna0] at hx; cases Result.ok_injective hx; exact Grows.refl _
    rw [if_neg hna0] at hx
    try dsimp only at hx
    by_cases hlen : na ≥ alloc.vec.Vec.len p.ri.args
    · rw [if_pos hlen] at hx; cases Result.ok_injective hx; exact Grows.refl _
    rw [if_neg hlen] at hx
    cases hr : r.result with
    | Own | Resolver =>
      rw [hr] at hx; cases Result.ok_injective hx; exact Grows.refl _
    | Fresh | PrimDispatch =>
      rw [hr] at hx
      repeat' (first
        | (rw [bind_eq_ok] at hx; obtain ⟨_, _, hx⟩ := hx)
        | (split at hx)
        | (simp only [uncurry_eq] at hx))
      all_goals first
        | (simp at hx; done)
        | (cases Result.ok_injective hx
           try have g1 := xreg_words_grows_x (by assumption)
           try have g2 := call_clobbers_grows_x (by assumption)
           try have g3 := call_roots_grows_x (by assumption)
           try have g4 := prim_query_call_grows (by assumption)
           try have g5 := arith_call_grows (by assumption)
           first
             | exact Grows.refl _
             | exact g4
             | exact g5
             | exact g1
             | exact g1.trans g2
             | exact g1.trans (g2.trans g3))
    | Arith =>
      rw [hr] at hx
      obtain ⟨⟨r2, ar1⟩, har, hx⟩ := (bind_eq_ok _ _ _).mp hx
      cases Result.ok_injective hx
      exact arith_call_grows har
  · rw [if_neg hsus] at hx
    repeat' (first
      | (rw [bind_eq_ok] at hx; obtain ⟨_, _, hx⟩ := hx)
      | (split at hx)
      | (simp only [uncurry_eq] at hx))
    all_goals first
      | (simp at hx; done)
      | (cases Result.ok_injective hx
         try have g1 := xreg_words_grows_x (by assumption)
         try have g2 := call_clobbers_grows_x (by assumption)
         try have g3 := call_roots_grows_x (by assumption)
         try have g4 := prim_query_call_grows (by assumption)
         try have g5 := arith_call_grows (by assumption)
         first
           | exact Grows.refl _
           | exact g4
           | exact g5
           | exact g1
           | exact g1.trans g2
           | exact g1.trans (g2.trans g3))

theorem rt_row_call_grows' {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {ar ar' : XA} {pos : Usize} {s : I64} {sym : beamc_core.mach.RtSym}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.rt_row_call p mf sigs ar pos s sym = ok (r, p', ar')) : Grows ar ar' :=
  rt_row_call_grows (x := (r, p', ar')) h

set_option maxHeartbeats 1000000 in
theorem float_un_grows {p : mach_verify.segprod.Prod} {ar ar' : XA} {code : U32} {dst src : U8}
    {s : I64} {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.float_un p ar code dst src s = ok (r, ar')) : Grows ar ar' := by
  unfold mach_verify.segprod.float_un at h
  grows_auto0

set_option maxHeartbeats 3000000 in
/-- **`jcc`** grows the arena. -/
theorem jcc_grows {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {cond : beamc_core.mach.Cond} {label : U32}
    {onPath : alloc.vec.Vec U32} {first prev first' prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.jcc p mf ar pos s cond label onPath first prev sub =
      ok (r, p', ar', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.jcc at h
  grows_auto3

set_option maxHeartbeats 1000000 in
theorem one_op_grows_Label {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Label x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_MovRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_MovRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MovRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_Load {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Load x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_Store {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Store x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_Lea {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Lea x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_AluRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRR x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_AluRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.AluRI x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_MulOvf {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.MulOvf x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_Shift {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Shift x0 x1 x2) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CmpRR {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRR x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CmpRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CmpRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_SetCC {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.SetCC x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_Jmp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jmp x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_Jcc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Jcc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  rcases one_op_jcc_split h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, hr⟩ | ⟨h1, rfl, rfl⟩
  · exact Grows.refl _
  · exact jcc_grows h1

set_option maxHeartbeats 1000000 in
theorem one_op_grows_DivRem {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.DivRem x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
/-- **`packed_export_call`** grows the arena. -/
theorem packed_export_call_grows {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {atoms : Slice String} {m f n : U32}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.packed_export_call p mf ar pos s atoms m f n = ok (r, p', ar')) : Grows ar ar' := by
  unfold mach_verify.segprod.packed_export_call at h
  grows_auto4

set_option maxHeartbeats 3000000 in
theorem one_op_grows_CallFunc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  rw [bind_eq_ok] at h
  obtain ⟨t1, -, h⟩ := h
  by_cases h1 : x0 = t1
  · rw [if_pos h1] at h
    grows_auto4
  · rw [if_neg h1] at h
    rw [bind_eq_ok] at h
    obtain ⟨t2, -, h⟩ := h
    by_cases h2 : x0 = t2
    · rw [if_pos h2] at h
      rw [bind_eq_ok] at h; obtain ⟨i2, -, h⟩ := h
      rw [bind_eq_ok] at h; obtain ⟨o, -, h⟩ := h
      cases o with
      | none => dsimp only at h; g_leaf
      | some k =>
        dsimp only at h
        rw [bind_eq_ok] at h; obtain ⟨i3, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨m, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨i4, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨i5, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨f, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨i6, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨i7, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨n, -, h⟩ := h
        rw [bind_eq_ok] at h; obtain ⟨b, -, h⟩ := h
        cases b
        · rw [if_neg Bool.false_ne_true] at h
          grows_auto4
          cases Result.ok_injective h
          exact packed_export_call_grows hx
        · rw [if_pos rfl] at h
          rw [bind_eq_ok] at h; obtain ⟨i8, -, h⟩ := h
          rw [bind_eq_ok] at h; obtain ⟨b1, -, h⟩ := h
          cases b1
          · rw [if_neg Bool.false_ne_true] at h
            g_leaf
          · rw [if_pos rfl] at h
            rw [bind_eq_ok] at h; obtain ⟨i9, -, h⟩ := h
            rw [bind_eq_ok] at h; obtain ⟨r0, -, h⟩ := h
            rw [bind_eq_ok] at h; obtain ⟨s, -, h⟩ := h
            rw [bind_eq_ok] at h; obtain ⟨⟨ws, ar1⟩, hcc, h⟩ := h
            refine (call_clobbers_grows hcc).trans ?_
            try simp only [uncurry_eq] at h
            rw [bind_eq_ok] at h; obtain ⟨⟨roots, ar2⟩, hcr, h⟩ := h
            refine (call_roots_grows hcr).trans ?_
            try simp only [uncurry_eq] at h
            rw [bind_eq_ok] at h; obtain ⟨b2, -, h⟩ := h
            cases b2
            · rw [if_neg Bool.false_ne_true] at h
              rw [bind_eq_ok] at h; obtain ⟨b3, -, h⟩ := h
              cases b3
              · rw [if_neg Bool.false_ne_true] at h
                g_leaf
              · rw [if_pos rfl] at h
                grows_auto4
            · rw [if_pos rfl] at h
              grows_auto4
    · rw [if_neg h2] at h
      grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CallRt_Yield {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .Yield x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CallRt_GcAlloc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .GcAlloc x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CallRt_GrowStack {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .GrowStack x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CallRt_Raise {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .Raise x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

/-- **`apply_words`** (a dynamic apply's module/fun and x registers) only grows the arena. -/
theorem apply_words_grows {p : mach_verify.segprod.Prod} {ar ar' : XA} {lead : Usize} {n : U32} {s : I64}
    {r : core.result.Result (alloc.vec.Vec U32) U16}
    (h : mach_verify.segprod.apply_words p ar lead n s = ok (r, ar')) : Grows ar ar' := by
  unfold mach_verify.segprod.apply_words at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar2, _⟩, h12, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h12
  · obtain ⟨_, -, h12⟩ := (bind_eq_ok _ _ _).mp h12
    obtain ⟨⟨_, ar3⟩, h2, h12⟩ := (bind_eq_ok _ _ _).mp h12
    try dsimp only at h12
    obtain ⟨_, -, h12⟩ := (bind_eq_ok _ _ _).mp h12
    have e12 := Result.ok_injective h12
    simp only [Prod.mk.injEq] at e12
    obtain ⟨rfl, -⟩ := e12
    obtain ⟨⟨_, ar4⟩, h3, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have g := (reg_grows h1).trans ((reg_grows h2).trans (xreg_words_grows h3))
    split at h <;>
      (obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
       have e := Result.ok_injective h
       simp only [Prod.mk.injEq] at e
       obtain ⟨-, rfl⟩ := e
       exact g)
  · have e12 := Result.ok_injective h12
    simp only [Prod.mk.injEq] at e12
    obtain ⟨rfl, -⟩ := e12
    obtain ⟨⟨_, ar4⟩, h3, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have g := (reg_grows h1).trans (xreg_words_grows h3)
    split at h <;>
      (obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
       have e := Result.ok_injective h
       simp only [Prod.mk.injEq] at e
       obtain ⟨-, rfl⟩ := e
       exact g)

set_option maxHeartbeats 3000000 in
/-- **`apply_call`** (`CallRt ApplyMfa`/`ApplyFun` before a `CallInd`) only grows the arena. -/
theorem apply_mfa_call_grows {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_call p mf ar pos s op lead = ok (r, p', ar')) : Grows ar ar' := by
  unfold mach_verify.segprod.apply_call at h
  grows_auto4

set_option maxHeartbeats 3000000 in
/-- **`apply_tail`** (`CallRt ApplyMfa`/`ApplyFun` before a tail jump) only grows the arena. -/
theorem apply_mfa_tail_grows {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {first prev first' prev' : U32} {op : U32} {lead : Usize}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.apply_tail p mf ar pos s first prev op lead = ok (r, p', ar', first', prev')) :
    Grows ar ar' := by
  unfold mach_verify.segprod.apply_tail at h
  grows_auto4

theorem one_op_grows_CallRt_ApplyMfa {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .ApplyMfa x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  exact (one_op_applyMfa h).1.elim (fun h => apply_mfa_tail_grows h.2) fun h => apply_mfa_call_grows h.2.1

theorem one_op_grows_CallRt_ApplyFun {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .ApplyFun x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  exact (one_op_applyFun h).1.elim (fun h => apply_mfa_tail_grows h.2) fun h => apply_mfa_call_grows h.2.1

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CallRt_Send {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .Send x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CallRt_RecvPeek {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .RecvPeek x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CallRt_RecvWait {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .RecvWait x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CallRt_RecvRemove {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .RecvRemove x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CallRt_BifAdd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BifAdd x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CallRt_BifSub {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BifSub x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CallRt_BifMul {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BifMul x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CallRt_BifDiv {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BifDiv x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CallRt_BifRem {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BifRem x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option hygiene false in
/-- `BifCmp`'s barrier row, a straight line: peel it bind by bind, chaining the arena's growth. -/
macro "bifcmp_peel" : tactic => `(tactic| (
  have g : Grows ar ar := Grows.refl _
  iterate 40 (try (first
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       first
         | replace g := g.trans (reg_grows hx)
         | replace g := g.trans (intern_grows' hx)
         | replace g := g.trans (sp_node_grows hx)
         | replace g := g.trans (call_clobbers_pinned_kept_grows hx)
         | skip)
    | (split at h <;> try subst_vars)
    | (simp only [uncurry_eq] at h)))
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, -, rfl, -⟩ := e
  exact g))

set_option maxHeartbeats 3000000 in
theorem one_op_grows_CallRt_BifCmp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BifCmp x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  rw [bind_eq_ok] at h
  obtain ⟨i, -, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨o, -, h⟩ := h
  cases o with
  | none =>
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, rfl, -⟩ := e
    exact Grows.refl _
  | some i1 =>
    simp only at h
    split at h
    · bifcmp_peel
    · bifcmp_peel
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, rfl, -⟩ := e
      exact Grows.refl _

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CallRt_MakeFun {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .MakeFun x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CallRt_Prim {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .Prim x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

private theorem bs_call_body_grows {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {collects : Bool}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (hx : (do
      let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 1#usize
      let (ms, ar1) ← mach_verify.segprod.reg p ar i s
      if collects then do
        let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 2#usize
        let o ← mach_verify.segprod.const_before mf pos i1
        match o with
        | none => ok (core.result.Result.Err mach_verify.segprod.ERR_CALLRT, ar1)
        | some c => do
          let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 4#usize
          let o1 ← mach_verify.segprod.const_before mf pos i2
          match o1 with
          | none => ok (core.result.Result.Err mach_verify.segprod.ERR_CALLRT, ar1)
          | some f => do
            let imm ← alloc.vec.Vec.push (alloc.vec.Vec.new U64) c
            let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 3#usize
            let o2 ← mach_verify.segprod.const_before mf pos i3
            let (ar2, imm1, args) ←
              match o2 with
              | none => do
                let (i4, ar3) ← mach_verify.segprod.reg p ar1 i3 s
                let args1 ← alloc.vec.Vec.push (alloc.vec.Vec.new U32) i4
                ok (ar3, imm, args1)
              | some bits => do
                let imm2 ← alloc.vec.Vec.push imm bits
                ok (ar1, imm2, alloc.vec.Vec.new U32)
            let imm2 ← alloc.vec.Vec.push imm1 f
            let args1 ← alloc.vec.Vec.push args ms
            let cret ← lift (UScalar.cast .U32 p.ri.cret)
            let s1 ← lift (Array.to_slice (Array.make 1#usize [cret]))
            let (ws, ar3) ← mach_verify.segprod.call_clobbers p ar2 s1
            if collects then do
              let (roots, ar4) ← mach_verify.segprod.call_roots p mf ar3 pos s
              ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
                (opt_verify.seg.StepKind.Barrier op imm2 args1 roots) ws), ar4)
            else
              ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
                (opt_verify.seg.StepKind.Barrier op imm2 args1
                  (alloc.vec.Vec.new opt_verify.seg.Loc)) ws), ar3)
      else do
        let i1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) p.ri.args 2#usize
        let (i2, ar2) ← mach_verify.segprod.reg p ar1 i1 s
        let args ← alloc.vec.Vec.push (alloc.vec.Vec.new U32) i2
        let args1 ← alloc.vec.Vec.push args ms
        let cret ← lift (UScalar.cast .U32 p.ri.cret)
        let s1 ← lift (Array.to_slice (Array.make 1#usize [cret]))
        let (ws, ar3) ← mach_verify.segprod.call_clobbers p ar2 s1
        if collects then do
          let (roots, ar4) ← mach_verify.segprod.call_roots p mf ar3 pos s
          ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
            (opt_verify.seg.StepKind.Barrier op (alloc.vec.Vec.new U64) args1 roots) ws), ar4)
        else
          ok (core.result.Result.Ok (mach_verify.segprod.Op.Step
            (opt_verify.seg.StepKind.Barrier op (alloc.vec.Vec.new U64) args1
              (alloc.vec.Vec.new opt_verify.seg.Loc)) ws), ar3)) = ok (r, ar')) :
    Grows ar ar' := by
  obtain ⟨i, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
  obtain ⟨⟨ms, ar1⟩, h1, hx⟩ := (bind_eq_ok _ _ _).mp hx
  have g1 : Grows ar ar1 := reg_grows h1
  cases collects
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx
    obtain ⟨i1, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    obtain ⟨⟨i2, ar2⟩, hr1, hx⟩ := (bind_eq_ok _ _ _).mp hx
    obtain ⟨args, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    obtain ⟨args1, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    obtain ⟨cret, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    obtain ⟨s1, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    obtain ⟨⟨ws, ar3⟩, hc, hx⟩ := (bind_eq_ok _ _ _).mp hx
    have e := Result.ok_injective hx
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact g1.trans ((reg_grows hr1).trans (call_clobbers_grows hc))
  · simp only [↓reduceIte] at hx
    obtain ⟨i1, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    obtain ⟨o, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
    cases o with
    | none =>
      have e := Result.ok_injective hx; cases e; exact g1
    | some c =>
      obtain ⟨i2, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨o1, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
      cases o1 with
      | none =>
        have e := Result.ok_injective hx; cases e; exact g1
      | some f =>
        obtain ⟨imm, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨i3, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨o2, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨⟨ar2, imm1, args⟩, hmid, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have g2 : Grows ar1 ar2 := by
          cases o2 with
          | none =>
            obtain ⟨⟨i4, ar3⟩, hr1, hmid⟩ := (bind_eq_ok _ _ _).mp hmid
            obtain ⟨args1, -, hmid⟩ := (bind_eq_ok _ _ _).mp hmid
            have e := Result.ok_injective hmid; cases e
            exact reg_grows hr1
          | some bits =>
            obtain ⟨imm2, -, hmid⟩ := (bind_eq_ok _ _ _).mp hmid
            have e := Result.ok_injective hmid; cases e
            exact Grows.refl _
        obtain ⟨imm2, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨args1, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨cret, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨s1, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨⟨ws, ar3⟩, hc, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨⟨roots, ar4⟩, hr, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have e := Result.ok_injective hx
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl⟩ := e
        exact g1.trans (g2.trans ((call_clobbers_grows hc).trans (call_roots_grows hr)))

private theorem bs_call_grows {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {op : U32} {collects : Bool}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (hx : mach_verify.segprod.bs_call p mf ar pos s op collects = ok (r, ar')) : Grows ar ar' := by
  unfold mach_verify.segprod.bs_call at hx
  split at hx
  · split at hx
    · have e := Result.ok_injective hx; cases e; exact Grows.refl _
    · exact bs_call_body_grows hx
  · exact bs_call_body_grows hx

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CallRt_BsStartMatch {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BsStartMatch x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨r1, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, -, rfl, -⟩ := e
  exact bs_call_grows h1

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CallRt_BsMatch {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BsMatch x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨⟨r1, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, -, rfl, -⟩ := e
  exact bs_call_grows h1

theorem one_op_grows_CallRt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  cases x0 with
  | Yield => exact one_op_grows_CallRt_Yield h
  | GcAlloc => exact one_op_grows_CallRt_GcAlloc h
  | GrowStack => exact one_op_grows_CallRt_GrowStack h
  | Raise => exact one_op_grows_CallRt_Raise h
  | ApplyMfa => exact one_op_grows_CallRt_ApplyMfa h
  | Send => exact one_op_grows_CallRt_Send h
  | RecvPeek => exact one_op_grows_CallRt_RecvPeek h
  | RecvWait => exact one_op_grows_CallRt_RecvWait h
  | RecvRemove => exact one_op_grows_CallRt_RecvRemove h
  | BifAdd => exact one_op_grows_CallRt_BifAdd h
  | BifSub => exact one_op_grows_CallRt_BifSub h
  | BifMul => exact one_op_grows_CallRt_BifMul h
  | BifDiv => exact one_op_grows_CallRt_BifDiv h
  | BifRem => exact one_op_grows_CallRt_BifRem h
  | BifCmp => exact one_op_grows_CallRt_BifCmp h
  | ApplyFun => exact one_op_grows_CallRt_ApplyFun h
  | MakeFun => exact one_op_grows_CallRt_MakeFun h
  | Prim => exact one_op_grows_CallRt_Prim h
  | BsStartMatch => exact one_op_grows_CallRt_BsStartMatch h
  | BsMatch => exact one_op_grows_CallRt_BsMatch h

set_option maxHeartbeats 1000000 in
theorem one_op_grows_TailJmpFunc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpFunc x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_GrowStack {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.GrowStack x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_FrameEnter {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameEnter x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_FrameExit {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameExit x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 3000000 in
theorem one_op_grows_Ret {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} 
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Ret pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_Trap {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} 
    (h : mach_verify.segprod.one_op p mf sigs atoms ar .Trap pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_LeaSym {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LeaSym x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_PrimDesc {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.PrimDesc x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_CallInd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallInd x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_TailJmpInd {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.TailJmpInd x0) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_LoadIdx {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.LoadIdx x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_Bswap {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.Bswap x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_RorRI {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.RorRI x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_FloatBin {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1} {x2} {x3}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatBin x0 x1 x2 x3) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_FloatSqrt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatSqrt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_FloatNeg {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatNeg x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_IntToFloat {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.IntToFloat x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_FloatToInt {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatToInt x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

set_option maxHeartbeats 1000000 in
theorem one_op_grows_FloatCmp {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {x0} {x1}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FloatCmp x0 x1) pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  unfold mach_verify.segprod.one_op at h
  simp only at h
  grows_auto4

/-- **`one_op`** grows the arena. -/
theorem one_op_grows {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {pos start : Usize} {sp sp' : I64} {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16} {op : beamc_core.mach.MachOp}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar op pos sp start onPath first prev sub =
      ok (r, p', ar', sp', onPath', first', prev', sub')) : Grows ar ar' := by
  cases op
  · exact one_op_grows_Label h
  · exact one_op_grows_MovRR h
  · exact one_op_grows_MovRI h
  · exact one_op_grows_Load h
  · exact one_op_grows_Store h
  · exact one_op_grows_Lea h
  · exact one_op_grows_AluRR h
  · exact one_op_grows_AluRI h
  · exact one_op_grows_MulOvf h
  · exact one_op_grows_Shift h
  · exact one_op_grows_CmpRR h
  · exact one_op_grows_CmpRI h
  · exact one_op_grows_SetCC h
  · exact one_op_grows_Jmp h
  · exact one_op_grows_Jcc h
  · exact one_op_grows_DivRem h
  · exact one_op_grows_CallFunc h
  · exact one_op_grows_CallRt h
  · exact one_op_grows_TailJmpFunc h
  · exact one_op_grows_GrowStack h
  · exact one_op_grows_FrameEnter h
  · exact one_op_grows_FrameExit h
  · exact one_op_grows_Ret h
  · exact one_op_grows_Trap h
  · exact one_op_grows_LeaSym h
  · exact one_op_grows_PrimDesc h
  · exact one_op_grows_CallInd h
  · exact one_op_grows_TailJmpInd h
  · exact one_op_grows_LoadIdx h
  · exact one_op_grows_Bswap h
  · exact one_op_grows_RorRI h
  · exact one_op_grows_FloatBin h
  · exact one_op_grows_FloatSqrt h
  · exact one_op_grows_FloatNeg h
  · exact one_op_grows_IntToFloat h
  · exact one_op_grows_FloatToInt h
  · exact one_op_grows_FloatCmp h

end BeamcProofs.CertCheck.SegprodTrace

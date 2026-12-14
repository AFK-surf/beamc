/-
Workflow E, E3-In (x86-64): the site clause of `ENC-IN-X86` (`X86SiteAt`) for the ops the local
layout does not cover (frame, return, trap, calls and tail jumps): the bytes the validator
compared at `encAddr` are the op's `emit_op` bytes under the function's saved-CSR mask, with the
function fixups resolved and the step length.
-/
import BeamcProofs.Sim.MachToIsa.VerifyLocalEnvX86
import BeamcProofs.Sim.MachToIsa.Trap
import BeamcProofs.Sim.MachToIsa.X86FrameEmit

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err label_inside_one expect_loop0_len
  expect_loop1_nil expect_loop2_nil expect_loop3_nil expect_loop4_nil expect_loop5_nil
  expect_loop6_nil expect_loop7_nil expect_loop8_copy)

theorem label_only_nonLabel {s : encode.verify.Step} {ops : Slice mach.MachOp} {op : mach.MachOp}
    (hop : ops.val[s.first.val]? = some op) (hnl : ∀ l, op ≠ .Label l) :
    encode.verify.label_only s ops = ok false := by
  have hix : Slice.index_usize ops (UScalar.cast .Usize s.first) = ok op :=
    slice_index_ok' ops _ op (by simpa using hop)
  unfold encode.verify.label_only
  simp only [lift, bind_ok]
  split_ifs <;> first
    | rfl
    | (simp only [hix, bind_ok]; cases op <;> first | rfl | exact absurd rfl (hnl _))

theorem step_sps_noSp {ops : Slice mach.MachOp} {first c : Std.Usize} {op : mach.MachOp}
    (len : Std.U32) (b : Bool) (hc : c.val = 1) (hop : ops.val[first.val]? = some op)
    (hsp : encode.verify.op_safepoint op = ok core.num.U32.MAX) :
    ∃ v, encode.verify.step_sps ops first c len b = ok (.Ok v) ∧ v.val = [] := by
  have hlen : first.val < ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
  have hmax := usize_max_ge
  have hp := ops.property
  obtain ⟨i, hi, vi⟩ := uadd_ok first 0#usize (by simp; scalar_tac)
  have hix : Slice.index_usize ops i = ok op := slice_index_ok' ops i op (by
    rw [vi]; simpa using hop)
  obtain ⟨k1, hk1, vk1⟩ := uadd_ok (0#usize : Std.Usize) 1#usize (by simp; omega)
  have hlt : (0#usize : Std.Usize) < c := by
    show (0#usize : Std.Usize).val < c.val; simp; omega
  have hge : ¬ (k1 < c) := by
    intro h; have : k1.val < c.val := h; simp at vk1; omega
  refine ⟨alloc.vec.Vec.new _, ?_, rfl⟩
  unfold encode.verify.step_sps encode.verify.step_sps_loop
  rw [loop]
  simp only [encode.verify.step_sps_loop.body, hlt, ite_true, hi, bind_ok, hix,
    hsp, bne_self_eq_false, Bool.false_eq_true, ite_false, hk1]
  rw [loop]
  simp only [encode.verify.step_sps_loop.body, hge, ite_false, bind_ok]
  have h1 : ¬ (alloc.vec.Vec.len (alloc.vec.Vec.new (Std.U32 × Std.U32)) > 1#usize) := by
    intro h; have : (1#usize : Std.Usize).val < (alloc.vec.Vec.len (alloc.vec.Vec.new (Std.U32 × Std.U32))).val := h
    simp at this
  have h2 : ¬ (alloc.vec.Vec.len (alloc.vec.Vec.new (Std.U32 × Std.U32)) = 1#usize) := by
    intro h; have := congrArg UScalar.val h; simp at this
  simp only [h1, h2, ite_false]

set_option maxHeartbeats 800000 in
theorem expect_x86_plain {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {sites sites' : encode.native.cold_copies.Sites}
    {relocs relocs' : alloc.vec.Vec encode.Relocation} {ex : encode.verify.Expect}
    {op : mach.MachOp}
    (hk : s.kind = encode.verify.STEP_OP) (hc : s.count = 1#u32)
    (hop : f.ops.val[s.first.val]? = some op) (hnl : ∀ l, op ≠ .Label l)
    (hsp : encode.verify.op_safepoint op = ok core.num.U32.MAX) {Q : List Std.U8 → Prop}
    (hemit : ∀ (e : encode.x86_64.X86Emitter) (st : encode.x86_64.OpsState),
      st.saved_csr_mask = f.saved_csr_mask → e.buf.val.length + 21 ≤ U32.max → ∃ e' bs,
        encode.x86_64.emit_op e st (alloc.vec.Vec.deref f.ops) (UScalar.cast .Usize s.first) 0#u32 =
          ok (1#usize, e', st) ∧ e'.buf.val = e.buf.val ++ bs ∧ Q bs)
    (h : encode.verify.expect_x86 prog f s sites relocs false = ok (.Ok ex, sites', relocs')) :
    ∃ bs, ex.bytes.val = bs ∧ ex.fields.val = [] ∧ ex.sps.val = [] ∧ Q bs := by
  have hmax := usize_max_ge
  have hcnt : UScalar.cast .Usize s.count = 1#usize := UScalar.eq_of_val_eq (by rw [hc]; simp)
  have hop' : (alloc.vec.Vec.deref f.ops).val[(UScalar.cast .Usize s.first).val]? = some op := by
    simpa [alloc.vec.Vec.deref] using hop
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
  obtain ⟨e1', he1', l1⟩ := expect_loop0_len s.phase s.phase.val
    ⟨alloc.vec.Vec.new _⟩ 0#usize (by simp) (by clear h; simp; scalar_tac)
  cases Result.ok_injective (he1.symm.trans he1')
  replace l1 : e1.buf.val.length = s.phase.val := by
    rw [l1]; show List.length ([] : List Std.U8) + _ = _; simp
  have hph : s.phase.val ≤ 255 := by clear h; scalar_tac
  obtain ⟨base, hbase, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hbase : ok (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf)) = ok base)
  -- not a label, not a table
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [label_only_nonLabel (by simpa [alloc.vec.Vec.deref] using hop) hnl] at hb
  cases Result.ok_injective hb
  rw [if_neg (by simp)] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨scr1, hscr1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hscr1 : ok (alloc.vec.Vec.new encode.Relocation) = ok scr1)
  -- the rule is `emit_op`
  obtain ⟨⟨r, em, sites1, scr2⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hr1, hst, hpf, htf, hrel, bs, hbuf, hblk⟩ := VerifyEnvKind0.x86_rule_emit hk (hemit _ _ rfl
    (show e1.buf.val.length + 21 ≤ U32.max by
      clear h hr
      have := hph; simp only [U32.max_eq]; omega)) hr
  subst hr1 hrel
  branch_ok 1#usize
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [if_neg (by simp)] at h
  rw [if_neg (by rw [hst]; simp)] at h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [label_inside_one _ _ _ (by simp)] at hb1
  cases Result.ok_injective hb1
  rw [if_neg (by simp)] at h
  -- no field
  obtain ⟨fl1, hfl1, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop1_nil _ _ (by rw [hst]; rfl)] at hfl1
  cases Result.ok_injective hfl1
  obtain ⟨⟨fl2, ok1⟩, hfl2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop2_nil _ _ _ (by rw [hst]; rfl)] at hfl2
  have e2 := Result.ok_injective hfl2
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  simp only [↓reduceIte] at h
  obtain ⟨fl3, hfl3, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop3_nil _ _ (by rw [hst]; rfl)] at hfl3
  cases Result.ok_injective hfl3
  obtain ⟨fl4, hfl4, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop4_nil _ _ (by rw [hpf]; rfl)] at hfl4
  cases Result.ok_injective hfl4
  obtain ⟨ok2, hok2, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop5_nil _ rfl] at hok2
  cases Result.ok_injective hok2
  rw [if_pos rfl] at h
  obtain ⟨fl5, hfl5, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop6_nil _ rfl] at hfl5
  cases Result.ok_injective hfl5
  obtain ⟨fl6, hfl6, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [expect_loop7_nil _ _ (by rw [htf]; rfl)] at hfl6
  cases Result.ok_injective hfl6
  -- no safepoint
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b2, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, hsps, hv⟩ := step_sps_noSp (c := 1#usize) _ b2 (by simp) hop' hsp
  rw [hsps] at hr1
  cases Result.ok_injective hr1
  branch_ok v
  -- the bytes
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨k, hkk, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hkk : ok (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf))) = ok k)
  obtain ⟨bytes1, hby, h⟩ := (bind_eq_ok _ _ _).mp h
  have vby := expect_loop8_copy _ _ _ _ _ rfl hby
  obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [show alloc.vec.Vec.is_empty em.st.fix_pos = ok true by rw [hst]; rfl] at hb3
  cases Result.ok_injective hb3
  rw [if_pos rfl] at h
  have e3 := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e3
  obtain ⟨rfl, _, _⟩ := e3
  refine ⟨bs, ?_, rfl, hv, hblk⟩
  show bytes1.val = bs
  rw [vby, hbuf]
  have hkv : (UScalar.cast .Usize (UScalar.cast .U32 (alloc.vec.Vec.len e1.buf))).val =
      e1.buf.val.length := by
    clear h; simp; scalar_tac
  simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, hkv]

/-- `prepare_x86_step` on a non-branch step outside a call stub is `expect_x86` without the
stack shift. -/
theorem prepare_step_gen {prog : mach.PhysMachProgram} {prims : encode.prim_table.PrimTable}
    {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {sites sites' : encode.native.cold_copies.Sites} {relocs relocs' : alloc.vec.Vec encode.Relocation}
    {o : Option encode.verify.Expect} {op : mach.MachOp}
    (hop : f.ops.val[s.first.val]? = some op)
    (hbr : encode.verify.op_is_branch op = ok false) (hout1 : s.out ≠ encode.verify.OUT_CALL_FIRST)
    (hout2 : s.out ≠ encode.verify.OUT_CALL_NEXT)
    (h : encode.verify.prepare_x86_step prog prims f s sites relocs = ok (.Ok o, sites', relocs')) :
    ∃ ex sites1, o = some ex ∧
      encode.verify.expect_x86 prog f s sites1 relocs false = ok (.Ok ex, sites', relocs') := by
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.MachOp) f.ops
      (UScalar.cast .Usize s.first) = ok op := vec_index_at f.ops _ op (by simpa using hop)
  unfold encode.verify.prepare_x86_step at h
  simp only [lift, bind_ok] at h
  vsplit
  obtain ⟨sites1, _, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [hix, bind_ok, hbr, Bool.and_false, Bool.false_eq_true,
    ite_false, hout1, decide_false, hout2] at h
  obtain ⟨⟨r, sites2, relocs1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e => branch_err e
  | Ok ex =>
    branch_ok ex
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨ex, sites1, rfl, hr⟩

/-- The emitter state an op of a function whose prologue saved `m` is emitted under. -/
def x86StMask (m : Std.U8) : encode.x86_64.OpsState := { x86OpsState0 with saved_csr_mask := m }

/-- The plain site ops: no field, no safepoint, the emitter state unchanged (`ret`, `ud2`, the
prologue, the epilogue and `jmp r64`). -/
def PlainSite : mach.MachOp → Prop
  | .Ret | .Trap | .FrameEnter _ | .FrameExit _ | .TailJmpInd _ => True
  | _ => False

/-- The bytes `emit_op` appends for a plain site op under mask `m`. -/
def plainSiteBytes (m : Nat) : mach.MachOp → List Std.U8
  | .Ret => retBytes
  | .Trap => [15#u8, 11#u8]
  | .FrameEnter fr => frameEnterBytes fr.val m
  | .FrameExit fr => frameExitBytes fr.val m
  | .TailJmpInd r => rexBytes false 4#u8 0#u8 r false ++ ([255#u8] ++ [⟨modrmRR 4#u8 r⟩])
  | _ => []

theorem emit_plainSite (e : Em) (st : encode.x86_64.OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) {op : mach.MachOp} (hop : ops.val[i.val]? = some op)
    (hp : PlainSite op) (hm : st.saved_csr_mask.val < 8)
    (hfr : ∀ fr, (op = .FrameEnter fr ∨ op = .FrameExit fr) → fr.val < 2 ^ 31)
    (h : e.buf.val.length + 13 ≤ U32.max) :
    ∃ e', encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st) ∧
      e'.buf.val = e.buf.val ++ plainSiteBytes st.saved_csr_mask.val op := by
  cases op with
  | Ret => exact x86_emit_ret e st ops i pb hop (by omega)
  | Trap => exact x86_emit_trap e st ops i pb hop (by omega)
  | FrameEnter fr => exact x86_emit_frameEnter e st ops i pb fr hop hm (hfr fr (.inl rfl)) h
  | FrameExit fr => exact x86_emit_frameExit e st ops i pb fr hop hm (hfr fr (.inr rfl)) h
  | TailJmpInd r =>
    obtain ⟨e', he, hb⟩ := op_rr1_emits e false 255#u8 4#u8 r false (by omega)
    refine ⟨e', ?_, hb⟩
    simp only [encode.x86_64.emit_op, slice_index_ok' ops i _ hop, bind_ok, lift, he]
  | _ => exact hp.elim

theorem plainSite_nonLabel {op : mach.MachOp} (hp : PlainSite op) : ∀ l, op ≠ .Label l := by
  intro l he; subst he; exact hp

theorem plainSite_sp {op : mach.MachOp} (hp : PlainSite op) :
    encode.verify.op_safepoint op = ok core.num.U32.MAX := by
  cases op <;> first | exact hp.elim | simp [encode.verify.op_safepoint]

theorem plainSite_branch {op : mach.MachOp} (hp : PlainSite op) :
    encode.verify.op_is_branch op = ok false := by
  cases op <;> first | exact hp.elim | simp [encode.verify.op_is_branch]

/-- **The plain site ops at their step** (x86-64, narrow build): `ret`, `ud2`, the prologue and
the epilogue at `encAddr k` are the bytes `emit_op` writes for the op alone from an empty emitter
under the function's saved-CSR mask, and the next op follows them. -/
theorem site_plain {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit)
    (hkind : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), prog.functions.val[i]? = some f →
      wit.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      PlainSite op → st.kind = encode.verify.STEP_OP)
    (hmask : ∀ (i : Nat) (f : mach.PhysMachFunction), prog.functions.val[i]? = some f →
      f.saved_csr_mask.val < 8)
    (hfr : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (fr : Std.U32),
      prog.functions.val[i]? = some f →
      (f.ops.val[k]? = some (.FrameEnter fr) ∨ f.ops.val[k]? = some (.FrameExit fr)) →
      fr.val < 2 ^ 31) :
    ∀ i, i < prog.functions.val.length → ∀ k op,
      (BeamcProofs.Sim.fnOps prog i)[k]? = some op → PlainSite op →
      ∃ e', encode.x86_64.emit_op ⟨alloc.vec.Vec.new _⟩
          (x86StMask (((prog.functions.val[i]?).map (·.saved_csr_mask)).getD 0#u8))
          (oneOp op) 0#usize 0#u32 =
          ok (1#usize, e', x86StMask (((prog.functions.val[i]?).map (·.saved_csr_mask)).getD 0#u8)) ∧
        X86BytesAt out.text.val (encAddr out addrs i k) e'.buf.val ∧
        encAddr out addrs i (k + 1) = encAddr out addrs i k + e'.buf.val.length ∧
        ∃ (fi : Std.Usize) (pf : encode.verify.PreparedFunc) (ex : encode.verify.Expect), fi.val = i ∧
          encode.verify.prepare_function prog wit out.target fi = ok (.Ok pf) ∧
          pf.x86.val[k]? = some (some ex) ∧ ex.bytes.val = e'.buf.val ∧ ex.fields.val = [] := by
  obtain ⟨pre, Ws, Cs, H⟩ := layout_ops ht h hw
  intro i hi k op hop hp
  obtain ⟨fi, rfl⟩ := fn_usize hi
  have hf : prog.functions.val[fi.val]? = some prog.functions.val[fi.val] :=
    List.getElem?_eq_getElem hi
  rw [fnOps_of hf] at hop
  set f := prog.functions.val[fi.val] with hfdef
  have hk : k < f.ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
  have hm := hmask _ _ hf
  have hfr' : ∀ fr, (op = .FrameEnter fr ∨ op = .FrameExit fr) → fr.val < 2 ^ 31 := by
    intro fr hfo
    rcases hfo with rfl | rfl
    · exact hfr _ _ k fr hf (.inl hop)
    · exact hfr _ _ k fr hf (.inr hop)
  obtain ⟨-, henc, hops⟩ := H fi _ hf
  obtain ⟨v, st, pf, e, len, hv, hst, hfirst, hc, -, hprep, hej, hl, hcb, -⟩ := hops k _ hop
  have hprep0 := hprep
  rw [ht] at hprep
  obtain ⟨o, s0, r0, s0', r0', ho, hstep⟩ := prep_step hf hprep hv hst
  rw [hej, Option.some.injEq] at ho
  subst ho
  have hop' : f.ops.val[st.first.val]? = some op := by rw [hfirst]; exact hop
  have hout := hw.out_none _ v k st hv hst
  have hkd := hkind _ _ v k st op hf hv hst hop' hp
  obtain ⟨ex, sites1, rfl, hex⟩ := prepare_step_gen hop' (plainSite_branch hp)
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST])
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_NEXT]) hstep
  obtain ⟨bs, hbs, hfl, hsp, rfl⟩ := expect_x86_plain
    (Q := (· = plainSiteBytes f.saved_csr_mask.val op)) hkd hc hop' (plainSite_nonLabel hp)
    (plainSite_sp hp) (fun e0 st0 hst0 hl0 => by
      obtain ⟨e', h1, h2⟩ := emit_plainSite e0 st0 (alloc.vec.Vec.deref f.ops)
        (UScalar.cast .Usize st.first) 0#u32 (by simpa [alloc.vec.Vec.deref] using hop') hp
        (by rw [hst0]; exact hm) hfr' (by omega)
      exact ⟨e', _, h1, h2, by rw [hst0]⟩) hex
  obtain ⟨w0, w1, hcb'⟩ := hcb ex rfl
  obtain ⟨hn, hle, hpfx⟩ := check_bytes_plain_len hfl hsp hcb'
  have hmask0 : (((prog.functions.val[fi.val]?).map (·.saved_csr_mask)).getD 0#u8) =
      f.saved_csr_mask := by simp [hf]
  rw [hmask0]
  obtain ⟨e', h1, h2⟩ := emit_plainSite ⟨alloc.vec.Vec.new _⟩ (x86StMask f.saved_csr_mask)
    (oneOp op) 0#usize 0#u32 (oneOp_get op) hp (by simpa [x86StMask] using hm) hfr'
    (by simp [alloc.vec.Vec.new, U32.max_eq])
  have hb : e'.buf.val = plainSiteBytes f.saved_csr_mask.val op := by
    rw [h2]; simp [alloc.vec.Vec.new, x86StMask]
  refine ⟨e', h1, ?_, ?_, fi, pf, ex, rfl, hprep0, hej, by rw [hbs, hb], hfl⟩
  · rw [hb, henc k (by omega), ← hbs]
    exact x86BytesAt_of_prefix hpfx (by omega)
  · rw [hb, henc (k + 1) (by omega), henc k (by omega), hl, hn, hbs]

end BeamcProofs.Sim.VerifyLocalX86

import BeamcProofs.RouteB.Checker.RtOutPrim
import BeamcProofs.Top.CutCallers

/-!
# `PrimOk` of a certified run's CUT program (EXC-RAW, PRIM-OF-IMAGE)

`primOk_wprog`: the premise `RtOutPrim.prim_site` takes, at the whole program of the accepted data (`CutProg.wprog`), at
every `CallRt Prim` the producer accepted:

* the descriptor argument is the word the function's `PrimDesc` loaded (`prim_desc_before_value`), and the
  linked program's table has that descriptor's code there. The second half is the premise `PrimsLinked`
  (PRIM-OF-IMAGE), which `PrimOfImage.primsLinked_inst` proves at a finished encoding;
* the count argument is the count the producer read (`count_before_value_straight`);
* the check the producer asked after the call leads into a propagation code (`PropCodeOf.code_of_check`), of a length
  the run has.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutPrim

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk (SegCalls)
open BeamcProofs.CertCheck.StructProg (ProgStruct)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.PropCodeOf (code_of_check)
open BeamcProofs.RouteB.Checker.RtOutPrim (PrimOk)
open BeamcProofs.RouteB.Checker.WholeStep (ProgStat)
open BeamcProofs.RouteB.E2 (LineRun Straight arg_of_ri count_before_value_straight lineRun_env lineRun_keeps
  prim_desc_before_sound straight_cons)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top.CutCtxOf BeamcProofs.Top.CutProg
open BeamcProofs.Top.CutPropCode (codeFacts_of)

variable {World : Type}

/-- A program that calls no primitive asks nothing of its image. -/
theorem primOk_of_none {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs}
    (S : ProgStat P mabi row sigs) (no : ∀ g pc sp, P.prog.opAt g pc ≠ some (.CallRt .Prim sp)) : PrimOk P := by
  intro g hg _ _ cl _ n0 hop _ _ _ _ _
  refine absurd ?_ (no g cl.pos.val n0)
  simp only [MachEv.Prog.opAt, (S.fn g hg).table.code, Option.bind_eq_bind, Option.bind_some]
  exact cl.atOp.trans (congrArg some hop)

theorem machStep_primDesc {ops : List beamc_core.mach.MachOp} {m m' : MState} {d : U8} {l : U32}
    (h : MachStep ops m m') (hop : ops[m.pc]? = some (.PrimDesc d l)) : m'.regs d.val = m.env.prims l := by
  cases h <;> simp_all [MState.set, MState.adv]

/-- **What `prim_desc_before` found is the register's value at `pos`**: the word of the descriptor `l` it read, on every
straight-line run into `pos` from the `PrimDesc` it found. -/
theorem prim_desc_before_value {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Usize} {r : U8}
    {pk : U32 × alloc.vec.Vec U64} (h : mach_verify.segprod.prim_desc_before mf pos r = ok (some pk)) :
    ∃ j l pd, j < pos.val ∧ Straight mf.ops.val j pos.val ∧ mf.ops.val[j]? = some (.PrimDesc r l) ∧
      mf.prims.val[l.val]? = some pd ∧
      encode.prim_key pd = ok pk ∧ ∀ st, LineRun mf.ops.val st j pos.val →
        (st pos.val).regs r.val = (st pos.val).env.prims l := by
  obtain ⟨j, l, pd, hj, hop, hpd, hkey, nw⟩ := prim_desc_before_sound h
  refine ⟨j, l, pd, hj, straight_cons hop trivial nw, hop, hpd, hkey, fun st run => ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
  have hd' : pos.val = (j + 1) + d := hd
  have s := machStep_primDesc (run.step j le_rfl hj) (by rw [run.pc j le_rfl hj.le]; exact hop)
  have e := (run.step j le_rfl hj).env_eq
  rw [hd'] at nw run ⊢
  rw [lineRun_env d (run.mono (Nat.le_succ j)), e]
  exact (lineRun_keeps d (run.mono (Nat.le_succ j)) nw).trans s

/-- **The linked program has the selected program's primitives** (PRIM-OF-IMAGE, `PrimOfImage.primsLinked_inst`): the
word a function loads for a descriptor `l` it uses names, in the image's primitive table, the code `encode.prim_key`
gives that descriptor, and for `UpdateRecord`, its `(size, indices)` payload. -/
def PrimsLinked (prog : MachEv.Prog) (mach' : BeamcCore.Mach.mach.PhysMachProgram) : Prop :=
  ∀ (g : Nat) (mf : BeamcCore.Mach.mach.PhysMachFunction), mach'.functions.val[g]? = some mf →
    ∀ (j : Nat) (d : U8) (l : U32), mf.ops.val[j]? = some (.PrimDesc d l) →
      ∀ pd (code : U32) (key : alloc.vec.Vec U64), mf.prims.val[l.val]? = some pd →
        encode.prim_key pd = ok (code, key) →
        prog.primOf ((prog.consts g).prims l).toNat = some code.val ∧
        ∀ sz idxs ip, pd = .UpdateRecord sz idxs ip →
          prog.primUpdateRecordOf ((prog.consts g).prims l).toNat = some (sz.val, idxs.val.map (·.val))

variable {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
  {certs : Slice BeamcCore.Opt.certfmt.Cert} {sigs : Slice (U32 × U32)} {E : CutEnv World}
  {p : BeamcCore.Opt.ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
  {D : Nat → CutFnData} {W : Nat → SegCalls} {rd : RunData}

private def u32le (v : Nat) : List Nat :=
  [v % 256, (v / 256) % 256, (v / 65536) % 256, (v / 16777216) % 256]

private theorem u32le_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : u32le a = u32le b) : a = b := by
  simp only [u32le, List.cons.injEq, and_true] at h
  omega

private theorem prim_key_loop_val {payload : alloc.vec.Vec Std.U8} {key key' : alloc.vec.Vec Std.U64}
    {i : Std.Usize} (h : encode.prim_key_loop payload key i = ok key') :
    key'.val = key.val ++ (payload.val.drop i.val).map (UScalar.cast .U64) := by
  unfold encode.prim_key_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s => key.val ++ (payload.val.drop i.val).map (UScalar.cast .U64) =
      s.1.val ++ (payload.val.drop s.2.val).map (UScalar.cast .U64))
    (fun r => r.val = key.val ++ (payload.val.drop i.val).map (UScalar.cast .U64))
    ?_ ?_ (key, i) key' rfl h
  · rintro ⟨k, j⟩ ⟨k1, j1⟩ inv step
    unfold encode.prim_key_loop.body at step
    dsimp only at step
    split at step
    · rename_i hlt
      obtain ⟨b, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨k2, hk2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨j2, hj2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨hj_lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
      have ej := BeamcProofs.Ssa.add1_ok _ _ hj2
      rw [inv, BeamcProofs.Ssa.push_ok _ _ _ hk2, ej, List.append_assoc]
      congr 1
      rw [List.drop_eq_getElem_cons hj_lt, List.map_cons]
      rfl
    · cases Result.ok_injective step
  · rintro ⟨k, j⟩ r inv step
    unfold encode.prim_key_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      have hge' : payload.val.length ≤ j.val := by
        change ¬ j.val < (alloc.vec.Vec.len payload).val at hge
        simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hge
        omega
      rw [inv, List.drop_eq_nil_of_le hge', List.map_nil, List.append_nil]

private theorem prim_key_payload_eq {op1 op2 : BeamcCore.Opt.ssa.PrimOp} {c1 c2 : U32}
    {p1 p2 : alloc.vec.Vec Std.U8} {code : U32} {key : alloc.vec.Vec U64}
    (hs1 : encode.serialize_prim op1 (alloc.vec.Vec.new Std.U8) = ok (c1, p1))
    (hs2 : encode.serialize_prim op2 (alloc.vec.Vec.new Std.U8) = ok (c2, p2))
    (hk1 : encode.prim_key op1 = ok (code, key))
    (hk2 : encode.prim_key op2 = ok (code, key)) : c1 = c2 ∧ p1.val.map UScalar.val = p2.val.map UScalar.val := by
  have extract : ∀ op c p, encode.serialize_prim op (alloc.vec.Vec.new Std.U8) = ok (c, p) →
      encode.prim_key op = ok (code, key) →
      c = code ∧ key.val = UScalar.cast .U64 code :: p.val.map (UScalar.cast .U64) := by
    intro op c p hs hk
    unfold encode.prim_key at hk
    obtain ⟨⟨c', p'⟩, hs', hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hs.symm.trans hs'))
    simp only [lift, bind_ok] at hk
    obtain ⟨k1, hk1', hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
    obtain ⟨k2, hk2', hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hk)
    refine ⟨rfl, ?_⟩
    rw [prim_key_loop_val hk2', BeamcProofs.Ssa.push_ok _ _ _ hk1']
    simp [alloc.vec.Vec.new]
  obtain ⟨rfl, ek1⟩ := extract op1 c1 p1 hs1 hk1
  obtain ⟨ec2, ek2⟩ := extract op2 c2 p2 hs2 hk2
  refine ⟨ec2.symm, ?_⟩
  have em := (List.cons.inj (ek1.symm.trans ek2)).2
  have emv := congrArg (List.map UScalar.val) em
  simp only [List.map_map, Function.comp_def, UScalar.cast_val_eq] at emv
  have hmod : ∀ (xs : List Std.U8), xs.map (fun b => b.val % 2 ^ UScalarTy.U64.numBits) = xs.map UScalar.val := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a tail ih =>
      simp only [List.map_cons, ih, List.cons.injEq, and_true]
      exact Nat.mod_eq_of_lt (by have := a.hBounds; scalar_tac)
  rwa [hmod p1.val, hmod p2.val] at emv

private theorem push_val {b b' : alloc.vec.Vec Std.U8} {x : Std.U8} (h : alloc.vec.Vec.push b x = ok b') :
    b'.val = b.val ++ [x] := BeamcProofs.Ssa.push_ok _ _ _ h

private theorem put_u32_val {buf buf' : alloc.vec.Vec Std.U8} {v : U32}
    (h : encode.put_u32 buf v = ok buf') : buf'.val.map UScalar.val = buf.val.map UScalar.val ++ u32le v.val := by
  have m0 : (8#i32 * 0#i32 : Result Std.I32) = ok 0#i32 := rfl
  have m1 : (8#i32 * 1#i32 : Result Std.I32) = ok 8#i32 := rfl
  have m2 : (8#i32 * 2#i32 : Result Std.I32) = ok 16#i32 := rfl
  have m3 : (8#i32 * 3#i32 : Result Std.I32) = ok 24#i32 := rfl
  have a0 : (0#i32 + 1#i32 : Result Std.I32) = ok 1#i32 := rfl
  have a1 : (1#i32 + 1#i32 : Result Std.I32) = ok 2#i32 := rfl
  have a2 : (2#i32 + 1#i32 : Result Std.I32) = ok 3#i32 := rfl
  have a3 : (3#i32 + 1#i32 : Result Std.I32) = ok 4#i32 := rfl
  have s0 : (v >>> 0#i32) = ok ⟨v.bv >>> 0⟩ := BeamcProofs.ushr_lit v 0 (by decide) (by decide) (by decide)
  have s1 : (v >>> 8#i32) = ok ⟨v.bv >>> 8⟩ := BeamcProofs.ushr_lit v 8 (by decide) (by decide) (by decide)
  have s2 : (v >>> 16#i32) = ok ⟨v.bv >>> 16⟩ := BeamcProofs.ushr_lit v 16 (by decide) (by decide) (by decide)
  have s3 : (v >>> 24#i32) = ok ⟨v.bv >>> 24⟩ := BeamcProofs.ushr_lit v 24 (by decide) (by decide) (by decide)
  have byte_eq : ∀ (k : Nat),
      (UScalar.cast .U8 ((⟨v.bv >>> k⟩ : Std.U32) &&& 255#u32) : Std.U8).val = (v.val / 2 ^ k) % 256 := by
    intro k
    rw [UScalar.cast_val_eq, UScalar.val_and]
    change ((v.bv >>> k).toNat &&& 255) % 256 = (v.val / 2 ^ k) % 256
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_mod _ _
  have unroll : ∀ (b : alloc.vec.Vec Std.U8) (i i' s : Std.I32) (k : Nat),
      (i < 4#i32) = True →
      (8#i32 * i : Result Std.I32) = ok s →
      (v >>> s : Result Std.U32) = ok ⟨v.bv >>> k⟩ →
      (i + 1#i32 : Result Std.I32) = ok i' →
      loop (fun (b1, i1) => encode.put_u32_loop.body v b1 i1) (b, i) = ok buf' →
      ∃ b', alloc.vec.Vec.push b (UScalar.cast .U8 ((⟨v.bv >>> k⟩ : Std.U32) &&& 255#u32)) = ok b' ∧
        loop (fun (b1, i1) => encode.put_u32_loop.body v b1 i1) (b', i') = ok buf' := by
    intro b i i' s k hlt hm hs ha h
    rw [loop] at h
    simp only [encode.put_u32_loop.body, hlt, ite_true, hm, hs, lift, bind_ok] at h
    obtain ⟨cf, hcf, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b', hb', hcf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcf
    rw [ha] at hcf
    simp only [bind_ok] at hcf
    obtain rfl := Result.ok_injective hcf
    exact ⟨b', hb', by simpa only [encode.put_u32_loop.body, lift, bind_ok] using h⟩
  unfold encode.put_u32 encode.put_u32_loop at h
  obtain ⟨b1, hb1, h⟩ := unroll buf 0#i32 1#i32 0#i32 0 (by decide) m0 s0 a0 h
  obtain ⟨b2, hb2, h⟩ := unroll b1 1#i32 2#i32 8#i32 8 (by decide) m1 s1 a1 h
  obtain ⟨b3, hb3, h⟩ := unroll b2 2#i32 3#i32 16#i32 16 (by decide) m2 s2 a2 h
  obtain ⟨b4, hb4, h⟩ := unroll b3 3#i32 4#i32 24#i32 24 (by decide) m3 s3 a3 h
  rw [loop] at h
  simp only [encode.put_u32_loop.body, show (4#i32 < 4#i32) = False by decide, ite_false, bind_ok] at h
  obtain rfl := Result.ok_injective h
  rw [push_val hb4, push_val hb3, push_val hb2, push_val hb1]
  simp only [List.map_append, List.map_singleton, List.append_assoc, u32le]
  rw [byte_eq 0, byte_eq 8, byte_eq 16, byte_eq 24]
  norm_num

private theorem put_vec_u32_loop_val {vs : Slice U32} {buf buf' : alloc.vec.Vec Std.U8} {i : Std.Usize}
    (h : encode.put_vec_u32_loop buf vs i = ok buf') :
    buf'.val.map UScalar.val = buf.val.map UScalar.val ++ (vs.val.drop i.val).flatMap (fun x => u32le x.val) := by
  unfold encode.put_vec_u32_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s => buf.val.map UScalar.val ++ (vs.val.drop i.val).flatMap (fun x => u32le x.val) =
      s.1.val.map UScalar.val ++ (vs.val.drop s.2.val).flatMap (fun x => u32le x.val))
    (fun r => r.val.map UScalar.val = buf.val.map UScalar.val ++ (vs.val.drop i.val).flatMap (fun x => u32le x.val))
    ?_ ?_ (buf, i) buf' rfl h
  · rintro ⟨b, j⟩ ⟨b1, j1⟩ inv step
    dsimp only at step
    unfold encode.put_vec_u32_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨x, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨b2, hb2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨j2, hj2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨hj_lt, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
      rw [inv, put_u32_val hb2, BeamcProofs.Ssa.add1_ok _ _ hj2, List.append_assoc]
      congr 1
      rw [List.drop_eq_getElem_cons hj_lt, List.flatMap_cons]
    · cases Result.ok_injective step
  · rintro ⟨b, j⟩ r inv step
    dsimp only at step
    unfold encode.put_vec_u32_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      have hge' : vs.val.length ≤ j.val := by
        change ¬ j.val < (Slice.len vs).val at hge
        simp only [Slice.len_val, Slice.length] at hge
        omega
      rw [inv, List.drop_eq_nil_of_le hge', List.flatMap_nil, List.append_nil]

private theorem u32le_list_inj {xs ys : List U32}
    (h : xs.flatMap (fun x => u32le x.val) = ys.flatMap (fun x => u32le x.val)) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [u32le] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [u32le] at h
    | cons y ys =>
      simp only [List.flatMap_cons, u32le, List.cons_append, List.nil_append, List.cons.injEq] at h
      have ex : x = y := UScalar.eq_of_val_eq (u32le_inj (by have := x.hBounds; scalar_tac)
        (by have := y.hBounds; scalar_tac) (by simp [u32le, h.1, h.2.1, h.2.2.1, h.2.2.2.1]))
      rw [ex, ih h.2.2.2.2]

private theorem serialize_updateRecord_val {sz : U32} {idxs : alloc.vec.Vec U32} {ip : Bool}
    {code : U32} {p : alloc.vec.Vec Std.U8}
    (h : encode.serialize_prim (.UpdateRecord sz idxs ip) (alloc.vec.Vec.new Std.U8) = ok (code, p)) :
    code = 10#u32 ∧
      p.val.map UScalar.val = u32le sz.val ++ u32le (if ip then 1 else 0) ++
        u32le (UScalar.cast .U32 (alloc.vec.Vec.len idxs)).val ++
        idxs.val.flatMap (fun x => u32le x.val) := by
  unfold encode.serialize_prim at h
  obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases ip
  · simp only [Bool.false_eq_true, ↓reduceIte, ssa.prim_opcode, bind_ok, ssa.PRIM_UPDATE_RECORD] at h
    obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b3, hb3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    unfold BeamcCore.CertCheck.ssa.prim_opcode at h
    simp only [bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp [BeamcCore.CertCheck.ssa.PRIM_UPDATE_RECORD], ?_⟩
    unfold encode.put_vec_u32 at hb3
    simp only [lift, bind_ok] at hb3
    obtain ⟨b2', hb2', hb3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb3
    rw [put_vec_u32_loop_val hb3, put_u32_val hb2', put_u32_val hb2, put_u32_val hb1]
    simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, List.append_assoc]
  · simp only [↓reduceIte, ssa.prim_opcode, bind_ok, ssa.PRIM_UPDATE_RECORD] at h
    obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b3, hb3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    unfold BeamcCore.CertCheck.ssa.prim_opcode at h
    simp only [bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨by simp [BeamcCore.CertCheck.ssa.PRIM_UPDATE_RECORD], ?_⟩
    unfold encode.put_vec_u32 at hb3
    simp only [lift, bind_ok] at hb3
    obtain ⟨b2', hb2', hb3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb3
    rw [put_vec_u32_loop_val hb3, put_u32_val hb2', put_u32_val hb2, put_u32_val hb1]
    simp [alloc.vec.Vec.new, alloc.vec.Vec.deref, List.append_assoc]

/-- Two `UpdateRecord` descriptors with the same `prim_key` have the same `(size, indices)`. -/
theorem prim_key_updateRecord_eq {pd : BeamcCore.Opt.ssa.PrimOp} {sz : U32} {idxs : alloc.vec.Vec U32} {ip : Bool}
    {code : U32} {key : alloc.vec.Vec U64}
    (h1 : encode.prim_key pd = ok (code, key))
    (h2 : encode.prim_key (.UpdateRecord sz idxs ip) = ok (code, key)) :
    ∃ ip', pd = .UpdateRecord sz idxs ip' := by
  have h1s := h1
  have h2s := h2
  unfold encode.prim_key at h1s h2s
  obtain ⟨⟨c1, p1⟩, hs1, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1s
  obtain ⟨⟨c2, p2⟩, hs2, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2s
  obtain ⟨rfl, hp⟩ := prim_key_payload_eq hs1 hs2 h1 h2
  obtain ⟨rfl, ep2⟩ := serialize_updateRecord_val hs2
  have hpd := (BeamcProofs.SsaSym.Ext.serialize_prim_admitted hs1).2.2.1 rfl
  obtain ⟨sz', idxs', ip', rfl⟩ := hpd
  obtain ⟨-, ep1⟩ := serialize_updateRecord_val hs1
  rw [ep1, ep2] at hp
  simp only [u32le, List.cons_append, List.nil_append, List.cons.injEq] at hp
  have esz : sz' = sz := UScalar.eq_of_val_eq (u32le_inj (by have := sz'.hBounds; scalar_tac)
    (by have := sz.hBounds; scalar_tac) (by simp [u32le, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1]))
  have eidxs : idxs' = idxs := alloc.vec.Vec.ext _ _ (u32le_list_inj hp.2.2.2.2.2.2.2.2.2.2.2.2)
  exact ⟨ip', by rw [esz, eidxs]⟩

/-- **The image's primitives are the producer's, at a certified run's CUT program.** -/
theorem primOk_wprog (st : ProgStruct low mach') (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    (U : CutCallers.UlensOk E.prog rd.ulens) (I : PrimsLinked E.prog mach') :
    PrimOk (wprog E p t mach'.functions.val.length D W rd) := by
  intro g hg ci m cl hC n0 hop code key r1 hr1 hdesc
  have hg : g < mach'.functions.val.length := hg
  have hC : (W g).C ci m = some cl := hC
  have hr1 : (W g).p0.ri.args.val[1]? = some r1 := hr1
  have hdesc : mach_verify.segprod.prim_desc_before (W g).mf cl.pos r1 = ok (some (code, key)) := hdesc
  have calls := A.calls g hg
  have ci_lt := A.dom g hg ci m cl hC
  have hpf : mach'.functions.val[g]? = some (W g).mf := by
    rw [A.mf g hg]
    exact (A.acc g hg).mf
  refine ⟨?_, fun r2 k hr2 hk => ?_, fun chk => ?_, fun sz idxs ip hpk => ?_⟩
  · obtain ⟨j, l, pd, hj, str, hop', hpd, hkey, main⟩ := prim_desc_before_value hdesc
    refine ⟨j, hj, str, fun ms run henv => ?_⟩
    have henv : (ms cl.pos.val).env = E.prog.consts g := henv
    show E.prog.primOf (E.arch.arg (ms cl.pos.val) 1).toNat = some code.val
    rw [arg_of_ri (ms cl.pos.val) calls.ri (by rw [L.arch]; rfl) hr1, main ms run, henv]
    exact (I g _ hpf j r1 l hop' pd code key hpd hkey).1
  · have hr2 : (W g).p0.ri.args.val[2]? = some r2 := hr2
    obtain ⟨j, hj, str, main⟩ := count_before_value_straight hk
    refine ⟨j, hj, str, fun ms run => ?_⟩
    show E.arch.arg (ms cl.pos.val) 2 = k.bv
    rw [arg_of_ri (ms cl.pos.val) calls.ri (by rw [L.arch]; rfl) hr2]
    exact main ms run
  · obtain ⟨l, imm, K, o1, hz⟩ := chk
    obtain ⟨code', F⟩ := codeFacts_of st L A hg
    obtain ⟨pcs, h1, h2, h3, h4⟩ := code_of_check F K o1 (.inr hz)
    exact ⟨_, pcs, code', U g _ _ code' h2.1 (by omega), h2, h3, h4, _, imm, o1, hz⟩
  · obtain ⟨j, l, pd, hj, str, hop', hpd, hkey, main⟩ := prim_desc_before_value hdesc
    obtain ⟨ip', rfl⟩ := prim_key_updateRecord_eq hkey hpk
    refine ⟨j, hj, str, fun ms run henv => ?_⟩
    have henv : (ms cl.pos.val).env = E.prog.consts g := henv
    show E.prog.primUpdateRecordOf (E.arch.arg (ms cl.pos.val) 1).toNat = some (sz.val, idxs.val.map (·.val))
    rw [arg_of_ri (ms cl.pos.val) calls.ri (by rw [L.arch]; rfl) hr1, main ms run, henv]
    exact (I g _ hpf j r1 l hop' _ code key hpd hkey).2 sz idxs ip' rfl

end BeamcProofs.Top.CutPrim

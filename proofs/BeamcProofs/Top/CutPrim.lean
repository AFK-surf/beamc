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
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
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

/-- Decode a single `ssa.BsSegment` into its `Spec.BinSegment` (either regular or UTF). -/
def bsSegModel (seg : BeamcCore.Opt.ssa.BsSegment) : Option BeamcProofs.Spec.BinSegment :=
  match BeamcProofs.Opt.Extracted.CoreToFullSsa.utfBinSegment seg with
  | some op => some op
  | none => BeamcProofs.Opt.Extracted.CoreToFullSsa.createBinSegment seg

/-- **The linked program has the selected program's primitives** (PRIM-OF-IMAGE, `PrimOfImage.primsLinked_inst`): the
word a function loads for a descriptor `l` it uses names, in the image's primitive table, the code `encode.prim_key`
gives that descriptor, and for `UpdateRecord` / `BsCreateBin`, its decoded payload. -/
def PrimsLinked (prog : MachEv.Prog) (mach' : BeamcCore.Mach.mach.PhysMachProgram) : Prop :=
  (∀ (g : Nat) (mf : BeamcCore.Mach.mach.PhysMachFunction), mach'.functions.val[g]? = some mf →
    ∀ (j : Nat) (d : U8) (l : U32), mf.ops.val[j]? = some (.PrimDesc d l) →
      ∀ pd (code : U32) (key : alloc.vec.Vec U64), mf.prims.val[l.val]? = some pd →
        encode.prim_key pd = ok (code, key) →
        prog.primOf ((prog.consts g).prims l).toNat = some code.val ∧
        (∀ sz idxs ip, pd = .UpdateRecord sz idxs ip →
          prog.primUpdateRecordOf ((prog.consts g).prims l).toNat = some (sz.val, idxs.val.map (·.val))) ∧
        (∀ u segs, pd = .BsCreateBin u segs →
          (segs.val.map (fun s => 16 + s.bytes.val.length + (4 - s.bytes.val.length % 4) % 4)).sum + 8 < 2 ^ 32 ∧
          (∀ s ∈ segs.val, s.bytes.val.length < 2 ^ 32) ∧
          ∀ bsSegs, segs.val.mapM bsSegModel = some bsSegs →
            prog.primBsCreateBinOf ((prog.consts g).prims l).toNat = some bsSegs)) ∧
  (∀ (g : Nat) (mf : BeamcCore.Mach.mach.PhysMachFunction), mach'.functions.val[g]? = some mf →
    ∀ (j : Nat) (d : U8) (l : U32), mf.ops.val[j]? = some (.PrimDesc d l) →
      ∀ (cls : Std.U64), mf.prims.val[l.val]? = some (.Raise cls) →
        prog.primRaiseClass ((prog.consts g).prims l).toNat = some cls.bv)

/-- The 8 little-endian bytes `encode.put_u64_loop` pushes for a `U64`. -/
theorem put_u64_loop_bytes (v : Std.U64) :
    ∀ (m : Nat) (buf : alloc.vec.Vec Std.U8) (i : Std.I32) (buf' : alloc.vec.Vec Std.U8),
      0 ≤ i.val → i.val ≤ 8 → (8 - i.val).toNat = m →
      encode.put_u64_loop buf v i = ok buf' →
      buf'.val.length = buf.val.length + m ∧
      (∀ k, k < buf.val.length → buf'.val[k]? = buf.val[k]?) ∧
      (∀ j : Nat, j < m → (buf'.val[buf.val.length + j]?).map UScalar.bv =
        some (((v.bv >>> (8 * (i.val.toNat + j))) &&& 255#64).setWidth 8)) := by
  intro m
  induction m with
  | zero =>
    intro buf i buf' hi1 hi2 hm h
    unfold encode.put_u64_loop at h
    rw [loop.eq_1] at h
    unfold encode.put_u64_loop.body at h
    dsimp only at h
    have hge : ¬ (i < 8#i32) := by change ¬ i.val < 8; omega
    simp only [hge, ↓reduceIte, bind_ok, Result.ok.injEq] at h
    subst h
    exact ⟨by simp, fun _ _ => rfl, fun _ hj => by omega⟩
  | succ m ih =>
    intro buf i buf' hi1 hi2 hm h
    unfold encode.put_u64_loop at h
    rw [loop.eq_1] at h
    unfold encode.put_u64_loop.body at h
    dsimp only at h
    have hlt : i < 8#i32 := by change i.val < 8; omega
    simp only [hlt, ↓reduceIte, lift, bind_ok] at h
    obtain ⟨stp, hstp, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i1, hi1', hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨i2, hi2', hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨buf1, hb1, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    obtain ⟨i5, hi5, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
    have hstp_eq : stp = ControlFlow.cont (buf1, i5) := Result.ok_injective hstp.symm
    subst hstp_eq
    simp only at h
    have vi1 : i1.val = 8 * i.val := by
      obtain ⟨z, hz, hv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1 (I32.mul_spec (x := 8#i32) (y := i) (by scalar_tac) (by scalar_tac))
      rw [hz] at hi1'; cases Result.ok_injective hi1'; simpa using hv
    have vi5 : i5.val = i.val + 1 := by
      obtain ⟨z, hz, hv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
        (I32.add_spec (x := i) (y := 1#i32) (by scalar_tac) (by scalar_tac))
      rw [hz] at hi5; cases Result.ok_injective hi5; simpa using hv
    have eb1 : buf1.val = buf.val ++ [UScalar.cast .U8 (i2 &&& 255#u64)] :=
      BeamcProofs.CertCheck.SubstMemo.vec_push_ok hb1
    have hi2_bv : i2.bv = v.bv >>> (8 * i.val.toNat) := by
      rw [BeamcProofs.ushr_ok v i1 (by omega) (by show i1.val.toNat < 64; omega)] at hi2'
      have hbv : i2.bv = v.bv >>> i1.toNat := by
        simpa using congrArg UScalar.bv (Result.ok_injective hi2').symm
      rw [hbv]
      have ht : i1.toNat = 8 * i.val.toNat := by simp [IScalar.toNat]; omega
      rw [ht]
    have hrec : encode.put_u64_loop buf1 v i5 = ok buf' := by
      unfold encode.put_u64_loop
      refine (congrArg (fun f => loop f (buf1, i5)) (funext fun ⟨a, b⟩ => ?_)).trans h
      unfold encode.put_u64_loop.body; simp only [lift, bind_ok]
    obtain ⟨rlen, rpre, rnew⟩ := ih buf1 i5 buf' (by omega) (by omega) (by omega) hrec
    have lb1 : buf1.val.length = buf.val.length + 1 := by rw [eb1]; simp
    refine ⟨by omega, fun k hk => ?_, fun j hj => ?_⟩
    · rw [rpre k (by omega), eb1, List.getElem?_append_left hk]
    · cases j with
      | zero =>
        rw [Nat.add_zero, rpre buf.val.length (by omega), eb1,
          List.getElem?_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.map_some, Option.some.injEq]
        show (UScalar.cast .U8 (i2 &&& 255#u64)).bv = ((v.bv >>> (8 * i.val.toNat)) &&& 255#64).setWidth 8
        rw [← hi2_bv]
        rfl
      | succ j =>
        have h' := rnew j (by omega)
        rw [lb1] at h'
        rw [show buf.val.length + (j + 1) = buf.val.length + 1 + j by omega, h']
        congr 2
        have : i5.val.toNat + j = i.val.toNat + (j + 1) := by omega
        rw [this]

/-- **Two `Raise` descriptors with the same `prim_key` have the same class word.** -/
private theorem prim_key_raise_inj {cls cls' : Std.U64} {key : alloc.vec.Vec U64}
    (h1 : encode.prim_key (.Raise cls) = ok (23#u32, key))
    (h2 : encode.prim_key (.Raise cls') = ok (23#u32, key)) : cls = cls' := by
  have b_of : ∀ (c : Std.U64), encode.prim_key (.Raise c) = ok (23#u32, key) →
      ∀ k, k < 8 → (key.val[1 + k]?).map UScalar.bv =
        some (((c.bv >>> (8 * k)) &&& 255#64).setWidth 64) := by
    intro c hc k hk
    unfold encode.prim_key at hc
    obtain ⟨⟨_, payload⟩, hser, hc⟩ := (bind_eq_ok _ _ _).mp hc
    unfold encode.serialize_prim encode.put_u64 at hser
    obtain ⟨payload', hput, hser⟩ := (bind_eq_ok _ _ _).mp hser
    obtain ⟨op', -, hser⟩ := (bind_eq_ok _ _ _).mp hser
    obtain ⟨-, hpy⟩ := Prod.mk.inj (Result.ok_injective hser)
    have hpy' : payload' = payload := hpy
    subst hpy'
    obtain ⟨plen, -, hpb⟩ := put_u64_loop_bytes c 8 (alloc.vec.Vec.new Std.U8) 0#i32 payload'
      (by decide) (by decide) rfl hput
    rw [show (alloc.vec.Vec.new Std.U8).val.length = 0 from rfl] at plen hpb
    simp only [Nat.zero_add] at plen hpb
    simp only [lift, bind_ok] at hc
    obtain ⟨k0, hk0, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨k1, hkl, hc⟩ := (bind_eq_ok _ _ _).mp hc
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hc)
    have k0_val : k0.val.length = 1 := by
      have := BeamcProofs.CertCheck.SubstMemo.vec_push_ok hk0
      rw [this]; rfl
    have k0_eq : ∀ (m : Nat) (acc : alloc.vec.Vec U64) (i : Std.Usize) (out : alloc.vec.Vec U64),
        payload'.val.length - i.val = m →
        encode.prim_key_loop payload' acc i = ok out →
        out.val = acc.val ++ (payload'.val.drop i.val).map (UScalar.cast .U64) := by
      intro m
      induction m with
      | zero =>
        intro acc i out hm h
        unfold encode.prim_key_loop at h
        rw [loop.eq_1] at h
        unfold encode.prim_key_loop.body at h
        dsimp only at h
        have hge : ¬ (i < alloc.vec.Vec.len payload') := by change ¬ i.val < payload'.val.length; omega
        simp only [hge, ↓reduceIte, bind_ok, Result.ok.injEq] at h
        subst h
        rw [List.drop_eq_nil_of_le (by omega)]; simp
      | succ m ih =>
        intro acc i out hm h
        unfold encode.prim_key_loop at h
        rw [loop.eq_1] at h
        unfold encode.prim_key_loop.body at h
        dsimp only at h
        have hlt : i < alloc.vec.Vec.len payload' := by change i.val < payload'.val.length; omega
        simp only [hlt, ↓reduceIte, lift, bind_ok] at h
        obtain ⟨stp, hstp, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b, hb, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
        obtain ⟨acc1, ha1, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
        obtain ⟨i4, hi4, hstp⟩ := (bind_eq_ok _ _ _).mp hstp
        have hstp_eq : stp = ControlFlow.cont (acc1, i4) := Result.ok_injective hstp.symm
        subst hstp_eq
        simp only at h
        obtain ⟨hbi, hbv⟩ := vidx_ok _ _ _ hb
        have ea1 := BeamcProofs.CertCheck.SubstMemo.vec_push_ok ha1
        have vi4 : i4.val = i.val + 1 := by
          obtain ⟨z, hz, hv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1 (Usize.add_spec (x := i) (y := 1#usize)
            (by have := payload'.property; simp [Usize.max] at *; omega))
          rw [hz] at hi4; cases Result.ok_injective hi4; simpa using hv
        have hrec : encode.prim_key_loop payload' acc1 i4 = ok out := by
          unfold encode.prim_key_loop
          refine (congrArg (fun f => loop f (acc1, i4)) (funext fun ⟨a, b⟩ => ?_)).trans h
          unfold encode.prim_key_loop.body; simp only [lift, bind_ok]
        have rest := ih acc1 i4 out (by omega) hrec
        rw [rest, ea1, List.append_assoc, List.singleton_append, vi4]
        congr 1
        rw [List.drop_eq_getElem_cons hbi, List.map_cons, hbv]
    have ekey := k0_eq payload'.val.length k0 0#usize k1 (by simp) hkl
    rw [ekey, List.getElem?_append_right (by omega)]
    simp only [k0_val, Nat.add_sub_cancel_left, List.getElem?_map]
    have hb := hpb k hk
    rw [show (0#i32 : Std.I32).val.toNat = 0 from rfl, Nat.zero_add] at hb
    rw [show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero]
    cases hp : payload'.val[k]? with
    | none => simp [hp] at hb
    | some byte =>
      rw [hp] at hb
      have hbyte : byte.bv = ((c.bv >>> (8 * k)) &&& 255#64).setWidth 8 := Option.some.inj hb
      show some (UScalar.cast .U64 byte).bv = _
      congr 1
      change byte.bv.setWidth 64 = _
      rw [hbyte]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
      by_cases h8 : i < 8
      · simp [h8]
      · simp only [h8, decide_false, Bool.false_and]
        have h255 : (255#64 : BitVec 64).getLsbD i = false := by
          change (255 : Nat).testBit i = false
          have hlt : 255 < 2 ^ i :=
            lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
          exact Nat.testBit_lt_two_pow hlt
        simp [h255]
  apply UScalar.eq_of_val_eq
  have hbyte : ∀ k, k < 8 → (cls.bv >>> (8 * k)) &&& 255#64 = (cls'.bv >>> (8 * k)) &&& 255#64 := by
    intro k hk
    have e1 := b_of cls h1 k hk
    have e2 := b_of cls' h2 k hk
    have ev := Option.some.inj (e1.symm.trans e2)
    simpa [BitVec.setWidth_eq] using ev
  have hbv_eq : cls.bv = cls'.bv := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hk := hbyte (i / 8) (by omega)
    have hbit := congrArg (fun x : BitVec 64 => x.getLsbD (i % 8)) hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight] at hbit
    have h255 : (255#64 : BitVec 64).getLsbD (i % 8) = true := by
      change (255 : Nat).testBit (i % 8) = true
      have : i % 8 < 8 := Nat.mod_lt _ (by decide)
      interval_cases (i % 8) <;> decide
    have heq : 8 * (i / 8) + i % 8 = i := by omega
    rw [h255, Bool.and_true, Bool.and_true, heq] at hbit
    exact hbit
  exact congrArg BitVec.toNat hbv_eq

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

private theorem u32le_len (v : Nat) : (u32le v).length = 4 := rfl

private theorem take4_u32le (a : Nat) (rest : List Nat) : (u32le a ++ rest).take 4 = u32le a := by
  simp [u32le]

private theorem append_cancel_l {α : Type _} {a b c : List α} (h : a ++ b = a ++ c) : b = c := by
  induction a with
  | nil => exact h
  | cons _ _ ih => exact ih (List.cons.inj h).2

private def bsKindCode : BeamcCore.Opt.ssa.BsKind → Nat
  | .Integer => 0 | .Float => 1 | .Binary => 2 | .Utf8 => 3 | .Utf16 => 4
  | .Utf32 => 5 | .String => 6 | .Append => 7 | .PrivateAppend => 8

private theorem bsKindCode_inj {a b : BeamcCore.Opt.ssa.BsKind} (h : bsKindCode a = bsKindCode b) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [bsKindCode] at h

private theorem put_bytes_padded_loop0_val {bs : Slice Std.U8} {buf buf' : alloc.vec.Vec Std.U8} {i : Std.Usize}
    (h : encode.put_bytes_padded_loop0 buf bs i = ok buf') :
    buf'.val.map UScalar.val = buf.val.map UScalar.val ++ (bs.val.drop i.val).map UScalar.val := by
  unfold encode.put_bytes_padded_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s => buf.val.map UScalar.val ++ (bs.val.drop i.val).map UScalar.val =
      s.1.val.map UScalar.val ++ (bs.val.drop s.2.val).map UScalar.val)
    (fun r => r.val.map UScalar.val = buf.val.map UScalar.val ++ (bs.val.drop i.val).map UScalar.val)
    ?_ ?_ (buf, i) buf' rfl h
  · rintro ⟨b, j⟩ ⟨b1, j1⟩ inv step
    dsimp only at step
    unfold encode.put_bytes_padded_loop0.body at step
    dsimp only at step
    split at step
    · obtain ⟨x, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨b2, hb2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨j2, hj2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨hj_lt, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
      rw [inv, push_val hb2, BeamcProofs.Ssa.add1_ok _ _ hj2, List.map_append, List.map_singleton,
        List.append_assoc]
      congr 1
      rw [List.drop_eq_getElem_cons hj_lt, List.map_cons]
      rfl
    · cases Result.ok_injective step
  · rintro ⟨b, j⟩ r inv step
    dsimp only at step
    unfold encode.put_bytes_padded_loop0.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      have hge' : bs.val.length ≤ j.val := by
        change ¬ j.val < (Slice.len bs).val at hge
        simp only [Slice.len_val, Slice.length] at hge
        omega
      rw [inv, List.drop_eq_nil_of_le hge', List.map_nil, List.append_nil]

private theorem put_bytes_padded_loop1_val {buf buf' : alloc.vec.Vec Std.U8}
    (h : encode.put_bytes_padded_loop1 buf = ok buf') :
    buf'.val.map UScalar.val =
      buf.val.map UScalar.val ++ List.replicate ((4 - buf.val.length % 4) % 4) 0 := by
  unfold encode.put_bytes_padded_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s => buf.val.map UScalar.val ++ List.replicate ((4 - buf.val.length % 4) % 4) 0 =
      s.val.map UScalar.val ++ List.replicate ((4 - s.val.length % 4) % 4) 0)
    (fun r => r.val.map UScalar.val =
      buf.val.map UScalar.val ++ List.replicate ((4 - buf.val.length % 4) % 4) 0)
    ?_ ?_ buf buf' rfl h
  · intro b b1 inv step
    unfold encode.put_bytes_padded_loop1.body at step
    dsimp only at step
    obtain ⟨m, hm, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    have hmv : m.val = b.val.length % 4 := by
      have sp := UScalar.rem_spec (x := alloc.vec.Vec.len b) (y := 4#usize) (by decide)
      obtain ⟨z, hz, hzv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp sp
      have eq : z = m := Result.ok_injective (hz.symm.trans hm)
      subst eq; simpa [alloc.vec.Vec.len] using hzv
    split at step
    · rename_i hne
      obtain ⟨b2, hb2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain rfl := ControlFlow.cont.inj (Result.ok_injective step)
      rw [inv, push_val hb2, List.map_append, List.map_singleton, List.length_append, List.length_singleton,
        List.append_assoc]
      congr 1
      have hne0 : b.val.length % 4 ≠ 0 := by
        intro h0
        have hm0 : m = 0#usize := UScalar.eq_of_val_eq (hmv.trans h0)
        subst hm0
        simp at hne
      have hrep : (4 - b.val.length % 4) % 4 = 1 + (4 - (b.val.length + 1) % 4) % 4 := by omega
      rw [hrep, List.replicate_add]; rfl
    · cases Result.ok_injective step
  · intro b r inv step
    unfold encode.put_bytes_padded_loop1.body at step
    dsimp only at step
    obtain ⟨m, hm, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    have hmv : m.val = b.val.length % 4 := by
      have sp := UScalar.rem_spec (x := alloc.vec.Vec.len b) (y := 4#usize) (by decide)
      obtain ⟨z, hz, hzv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp sp
      have eq : z = m := Result.ok_injective (hz.symm.trans hm)
      subst eq; simpa [alloc.vec.Vec.len] using hzv
    split at step
    · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i heq
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      have h0 : b.val.length % 4 = 0 := hmv.symm.trans (by simpa using heq)
      rw [inv, h0]; simp

private theorem put_bytes_padded_val {buf buf' : alloc.vec.Vec Std.U8} {bs : Slice Std.U8}
    (hmod : buf.val.length % 4 = 0)
    (h : encode.put_bytes_padded buf bs = ok buf') :
    buf'.val.map UScalar.val = buf.val.map UScalar.val ++
      u32le (UScalar.cast .U32 (Slice.len bs)).val ++
      bs.val.map UScalar.val ++ List.replicate ((4 - bs.val.length % 4) % 4) 0 := by
  unfold encode.put_bytes_padded at h
  simp only [lift, bind_ok] at h
  obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  rw [put_bytes_padded_loop1_val h, put_bytes_padded_loop0_val hb2, put_u32_val hb1]
  have hlen2 : b2.val.length = buf.val.length + 4 + bs.val.length := by
    have h1 : b2.val.map UScalar.val = buf.val.map UScalar.val ++ u32le (UScalar.cast .U32 (Slice.len bs)).val ++ bs.val.map UScalar.val := by
      rw [put_bytes_padded_loop0_val hb2, put_u32_val hb1]; rfl
    have h2 := congrArg List.length h1
    simp only [List.length_map, List.length_append, u32le_len] at h2
    omega
  have hpad : (4 - b2.val.length % 4) % 4 = (4 - bs.val.length % 4) % 4 := by
    have hrem : b2.val.length % 4 = bs.val.length % 4 := by omega
    rw [hrem]
  rw [hpad]
  simp only [show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero, List.append_assoc]

private theorem bs_kind_code_val {k : BeamcCore.Opt.ssa.BsKind} {c : U32}
    (h : encode.bs_kind_code k = ok c) : c.val = bsKindCode k := by
  cases k <;> (
    unfold encode.bs_kind_code at h
    have e := Result.ok_injective h
    subst e
    simp [bsKindCode, ssa.BSK_INTEGER, ssa.BSK_FLOAT, ssa.BSK_BINARY, ssa.BSK_UTF8, ssa.BSK_UTF16,
      ssa.BSK_UTF32, ssa.BSK_STRING, ssa.BSK_APPEND, ssa.BSK_PRIVATE_APPEND])

private def bsSegBytes (seg : BeamcCore.Opt.ssa.BsSegment) : List Nat :=
  let bs := seg.bytes.val.map UScalar.val
  let pad := (4 - bs.length % 4) % 4
  u32le (bsKindCode seg.kind) ++ u32le seg.unit.val ++ u32le seg.flags.val ++
    u32le (bs.length % 2 ^ 32) ++ bs ++ List.replicate pad 0

private theorem bsSegBytes_len_mod4 (seg : BeamcCore.Opt.ssa.BsSegment) :
    (bsSegBytes seg).length % 4 = 0 := by
  simp only [bsSegBytes, List.length_append, u32le_len, List.length_map, List.length_replicate]
  omega

private theorem serialize_prim_loop_val {segs : alloc.vec.Vec BeamcCore.Opt.ssa.BsSegment}
    {buf buf' : alloc.vec.Vec Std.U8} {i : Std.Usize}
    (hmod : buf.val.length % 4 = 0)
    (h : encode.serialize_prim_loop segs buf i = ok buf') :
    buf'.val.map UScalar.val =
      buf.val.map UScalar.val ++ (segs.val.drop i.val).flatMap bsSegBytes := by
  unfold encode.serialize_prim_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s => s.1.val.length % 4 = 0 ∧
      buf.val.map UScalar.val ++ (segs.val.drop i.val).flatMap bsSegBytes =
        s.1.val.map UScalar.val ++ (segs.val.drop s.2.val).flatMap bsSegBytes)
    (fun r => r.val.map UScalar.val =
      buf.val.map UScalar.val ++ (segs.val.drop i.val).flatMap bsSegBytes)
    ?_ ?_ (buf, i) buf' ⟨hmod, rfl⟩ h
  · rintro ⟨b, j⟩ ⟨b1, j1⟩ ⟨hbmod, hacc⟩ step
    dsimp only at hbmod hacc step
    unfold encode.serialize_prim_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨seg, hseg, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨kc, hkc, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨o2, ho2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨o3, ho3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨o4, ho4, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨j2, hj2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨hj_lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hseg
      have ho3_map : o3.val.map UScalar.val =
          b.val.map UScalar.val ++ u32le (bsKindCode segs.val[j.val].kind) ++
            u32le segs.val[j.val].unit.val ++ u32le segs.val[j.val].flags.val := by
        rw [put_u32_val ho3, put_u32_val ho2, put_u32_val ho1, bs_kind_code_val hkc]
      have ho3_mod : o3.val.length % 4 = 0 := by
        have hlen3 : o3.val.length = b.val.length + 12 := by
          have := congrArg List.length ho3_map
          simp only [List.length_map, List.length_append, u32le_len] at this
          exact this
        rw [hlen3]; omega
      have ho4_map : o4.val.map UScalar.val = b.val.map UScalar.val ++ bsSegBytes segs.val[j.val] := by
        rw [put_bytes_padded_val ho3_mod ho4, ho3_map]
        simp only [bsSegBytes, alloc.vec.Vec.deref, UScalar.cast_val_eq, Slice.len_val, Slice.length,
          Slice.from_val, UScalarTy.numBits, List.length_map, List.append_assoc]
      have ho4_mod : o4.val.length % 4 = 0 := by
        have hlen4 : o4.val.length = b.val.length + (bsSegBytes segs.val[j.val]).length := by
          have := congrArg List.length ho4_map
          simp only [List.length_map, List.length_append] at this
          exact this
        have hsegm := bsSegBytes_len_mod4 segs.val[j.val]
        rw [hlen4]; omega
      refine ⟨ho4_mod, ?_⟩
      rw [hacc, ho4_map, BeamcProofs.Ssa.add1_ok _ _ hj2, List.drop_eq_getElem_cons hj_lt,
        List.flatMap_cons, List.append_assoc]
    · cases Result.ok_injective step
  · rintro ⟨b, j⟩ r ⟨-, hacc⟩ step
    dsimp only at step
    unfold encode.serialize_prim_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      have hge' : segs.val.length ≤ j.val := by
        have hge'' : ¬ j.val < segs.val.length := by simpa [alloc.vec.Vec.len] using hge
        omega
      rw [hacc, List.drop_eq_nil_of_le hge', List.flatMap_nil, List.append_nil]

private theorem serialize_bsCreateBin_val {u : U32} {segs : alloc.vec.Vec BeamcCore.Opt.ssa.BsSegment}
    {code : U32} {p : alloc.vec.Vec Std.U8}
    (h : encode.serialize_prim (.BsCreateBin u segs) (alloc.vec.Vec.new Std.U8) = ok (code, p)) :
    code = 48#u32 ∧
      p.val.map UScalar.val = u32le u.val ++
        u32le (UScalar.cast .U32 (alloc.vec.Vec.len segs)).val ++
        segs.val.flatMap bsSegBytes := by
  unfold encode.serialize_prim at h
  obtain ⟨o1, ho1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  simp only [lift, bind_ok] at h
  obtain ⟨o2, ho2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨o3, ho3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  simp only [ssa.prim_opcode, bind_ok] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have ho2_map : o2.val.map UScalar.val =
      u32le u.val ++ u32le (UScalar.cast .U32 (alloc.vec.Vec.len segs)).val := by
    rw [put_u32_val ho2, put_u32_val ho1]
    simp [alloc.vec.Vec.new, List.append_assoc]
  have ho2_mod : o2.val.length % 4 = 0 := by
    have hlen2 := congrArg List.length ho2_map
    simp only [List.length_map, List.length_append, u32le_len] at hlen2
    omega
  refine ⟨by simp [ssa.PRIM_BS_CREATE_BIN], ?_⟩
  rw [serialize_prim_loop_val ho2_mod ho3, ho2_map]
  simp only [show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero, List.append_assoc]

private theorem bsSegs_flatMap_inj :
    ∀ {xs ys : List BeamcCore.Opt.ssa.BsSegment},
      (∀ x ∈ xs, x.bytes.val.length < 2 ^ 32) →
      (∀ y ∈ ys, y.bytes.val.length < 2 ^ 32) →
      xs.flatMap bsSegBytes = ys.flatMap bsSegBytes → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by simp [bsSegBytes, u32le] at h
  | x :: _, [], _, _, h => by simp [bsSegBytes, u32le] at h
  | x :: xs, y :: ys, hxs, hys, h => by
    have hxlt : x.bytes.val.length < 2 ^ 32 := hxs x List.mem_cons_self
    have hylt : y.bytes.val.length < 2 ^ 32 := hys y List.mem_cons_self
    simp only [List.flatMap_cons, bsSegBytes, Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt,
      List.append_assoc] at h
    have ek_l : u32le (bsKindCode x.kind) = u32le (bsKindCode y.kind) := by
      simpa only [take4_u32le] using congrArg (List.take 4) h
    have ek : x.kind = y.kind := bsKindCode_inj (u32le_inj
      (by cases x.kind <;> simp [bsKindCode]) (by cases y.kind <;> simp [bsKindCode]) ek_l)
    rw [ek_l] at h
    have h1 := append_cancel_l h
    have eu_l : u32le x.unit.val = u32le y.unit.val := by
      simpa only [take4_u32le] using congrArg (List.take 4) h1
    have eu : x.unit = y.unit := UScalar.eq_of_val_eq (u32le_inj
      (by have := x.unit.hBounds; scalar_tac) (by have := y.unit.hBounds; scalar_tac) eu_l)
    rw [eu_l] at h1
    have h2 := append_cancel_l h1
    have ef_l : u32le x.flags.val = u32le y.flags.val := by
      simpa only [take4_u32le] using congrArg (List.take 4) h2
    have ef : x.flags = y.flags := UScalar.eq_of_val_eq (u32le_inj
      (by have := x.flags.hBounds; scalar_tac) (by have := y.flags.hBounds; scalar_tac) ef_l)
    rw [ef_l] at h2
    have h3 := append_cancel_l h2
    simp only [List.length_map, Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at h3
    have el_l : u32le x.bytes.val.length = u32le y.bytes.val.length := by
      simpa only [take4_u32le] using congrArg (List.take 4) h3
    have el : x.bytes.val.length = y.bytes.val.length := u32le_inj hxlt hylt el_l
    rw [el_l] at h3
    have h4 := append_cancel_l h3
    have eb_l : x.bytes.val.map UScalar.val = y.bytes.val.map UScalar.val := by
      have := congrArg (List.take x.bytes.val.length) h4
      simpa [List.take_append_of_le_length, List.length_map, el] using this
    have eb : x.bytes = y.bytes := alloc.vec.Vec.ext _ _ (by
      refine List.ext_getElem el fun k hk1 hk2 => ?_
      have := congrArg (fun l => l[k]?) eb_l
      simp only [List.getElem?_map, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2,
        Option.map_some, Option.some.injEq] at this
      exact UScalar.eq_of_val_eq this)
    rw [eb_l] at h4
    have h5 := append_cancel_l h4
    rw [el] at h5
    have h6 := append_cancel_l h5
    have exy : x = y := by cases x; cases y; simp_all
    rw [exy, bsSegs_flatMap_inj
      (fun a ha => hxs a (List.mem_cons_of_mem _ ha))
      (fun a ha => hys a (List.mem_cons_of_mem _ ha)) h6]

private theorem bsSegs_byte_le : ∀ {ss : List BeamcCore.Opt.ssa.BsSegment} {s},
    s ∈ ss → s.bytes.val.length ≤ (ss.flatMap bsSegBytes).length
  | [], _, h => nomatch h
  | x :: xs, s, h => by
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | hrest
    · have : s.bytes.val.length ≤ (bsSegBytes s).length := by
        simp only [bsSegBytes, List.length_append, u32le_len, List.length_map, List.length_replicate]; omega
      omega
    · exact Nat.le_trans (bsSegs_byte_le hrest) (Nat.le_add_left _ _)

private theorem bsSegs_flatMap_len_eq : ∀ ss : List BeamcCore.Opt.ssa.BsSegment,
    (ss.flatMap bsSegBytes).length =
      (ss.map (fun s => 16 + s.bytes.val.length + (4 - s.bytes.val.length % 4) % 4)).sum
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      bsSegBytes, u32le_len, List.length_map, List.length_replicate, bsSegs_flatMap_len_eq xs]

/-- Two `BsCreateBin` descriptors with the same `prim_key` have the same `(unit, segments)`. -/
theorem prim_key_bsCreateBin_eq {pd : BeamcCore.Opt.ssa.PrimOp} {u : U32}
    {segs : alloc.vec.Vec BeamcCore.Opt.ssa.BsSegment}
    {code : U32} {key : alloc.vec.Vec U64}
    (h1 : encode.prim_key pd = ok (code, key))
    (h2 : encode.prim_key (.BsCreateBin u segs) = ok (code, key))
    (hp1_lt : ∀ u' segs', pd = .BsCreateBin u' segs' →
      (segs'.val.map (fun s => 16 + s.bytes.val.length + (4 - s.bytes.val.length % 4) % 4)).sum + 8 < 2 ^ 32)
    (hlt1 : ∀ u' segs', pd = .BsCreateBin u' segs' → ∀ s ∈ segs'.val, s.bytes.val.length < 2 ^ 32) :
    pd = .BsCreateBin u segs := by
  have h1s := h1
  have h2s := h2
  unfold encode.prim_key at h1s h2s
  obtain ⟨⟨c1, p1⟩, hs1, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1s
  obtain ⟨⟨c2, p2⟩, hs2, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2s
  obtain ⟨rfl, hp⟩ := prim_key_payload_eq hs1 hs2 h1 h2
  obtain ⟨hc48, ep2⟩ := serialize_bsCreateBin_val hs2
  have hpd := (BeamcProofs.SsaSym.Ext.serialize_prim_admitted hs1).2.2.2.2.2.2.2.2.2.1 hc48
  obtain ⟨u', segs', rfl⟩ := hpd
  obtain ⟨-, ep1⟩ := serialize_bsCreateBin_val hs1
  have hlen_p2 : p2.val.length < 2 ^ 32 := by
    have hsum1 := hp1_lt u' segs' rfl
    have hlen1 : p1.val.length = (segs'.val.flatMap bsSegBytes).length + 8 := by
      have := congrArg List.length ep1
      simp only [List.length_map, List.length_append, u32le_len] at this; omega
    have hlen_eq : p1.val.length = p2.val.length := by simpa [List.length_map] using congrArg List.length hp
    rw [bsSegs_flatMap_len_eq] at hlen1
    omega
  have hlt2 : ∀ s ∈ segs.val, s.bytes.val.length < 2 ^ 32 := by
    intro s hs
    have h1 := bsSegs_byte_le hs
    have h2 : (segs.val.flatMap bsSegBytes).length ≤ p2.val.length := by
      have := congrArg List.length ep2
      simp only [List.length_map, List.length_append, u32le_len] at this; omega
    omega
  rw [ep1, ep2] at hp
  simp only [List.append_assoc] at hp
  have eu_l : u32le u'.val = u32le u.val := by
    simpa only [take4_u32le] using congrArg (List.take 4) hp
  have eu : u' = u := UScalar.eq_of_val_eq (u32le_inj
    (by have := u'.hBounds; scalar_tac) (by have := u.hBounds; scalar_tac) eu_l)
  rw [eu_l] at hp
  have hp1 := append_cancel_l hp
  have ec_l : u32le (UScalar.cast .U32 (alloc.vec.Vec.len segs')).val =
      u32le (UScalar.cast .U32 (alloc.vec.Vec.len segs)).val := by
    simpa only [take4_u32le] using congrArg (List.take 4) hp1
  rw [ec_l] at hp1
  have hp2 := append_cancel_l hp1
  have esegs : segs' = segs := alloc.vec.Vec.ext _ _
    (bsSegs_flatMap_inj (hlt1 u' segs' rfl) hlt2 hp2)
  rw [eu, esegs]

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
  refine ⟨?_, ?_, fun r2 k hr2 hk => ?_, fun chk => ?_, fun sz idxs ip hpk => ?_, fun u segs bsSegs hpk hmapM => ?_⟩
  · obtain ⟨j, l, pd, hj, str, hop', hpd, hkey, main⟩ := prim_desc_before_value hdesc
    refine ⟨j, hj, str, fun ms run henv => ?_⟩
    have henv : (ms cl.pos.val).env = E.prog.consts g := henv
    show E.prog.primOf (E.arch.arg (ms cl.pos.val) 1).toNat = some code.val
    rw [arg_of_ri (ms cl.pos.val) calls.ri (by rw [L.arch]; rfl) hr1, main ms run, henv]
    exact (I.1 g _ hpf j r1 l hop' pd code key hpd hkey).1
  · intro cls hcode hkey'
    subst hcode
    obtain ⟨r1', key', hr1', hdesc', hkey_cls⟩ := hkey'
    obtain ⟨j, l, pd, hj, str, hop', hpd, hkey, main⟩ := prim_desc_before_value hdesc
    obtain rfl : r1 = r1' := Option.some.inj (hr1.symm.trans hr1')
    obtain rfl : key = key' := by
      have := Option.some.inj (Result.ok_injective (hdesc.symm.trans hdesc'))
      exact (Prod.mk.inj this).2
    obtain ⟨cls', rfl⟩ := (BeamcProofs.SsaSym.Ext.prim_key_admitted hkey).2.2.2.2.2.2.2.2.1 rfl
    obtain rfl : cls' = cls := prim_key_raise_inj hkey hkey_cls
    refine ⟨j, hj, str, fun ms run henv => ?_⟩
    have henv : (ms cl.pos.val).env = E.prog.consts g := henv
    show E.prog.primRaiseClass (E.arch.arg (ms cl.pos.val) 1).toNat = some cls'.bv
    rw [arg_of_ri (ms cl.pos.val) calls.ri (by rw [L.arch]; rfl) hr1, main ms run, henv]
    exact I.2 g _ hpf j r1 l hop' cls' hpd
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
    exact (I.1 g _ hpf j r1 l hop' _ code key hpd hkey).2.1 sz idxs ip' rfl
  · obtain ⟨j, l, pd, hj, str, hop', hpd, hkey, main⟩ := prim_desc_before_value hdesc
    have hpd_eq := prim_key_bsCreateBin_eq hkey hpk
      (fun u' segs' h' => ((I.1 g _ hpf j r1 l hop' _ code key hpd hkey).2.2 u' segs' h').1)
      (fun u' segs' h' => ((I.1 g _ hpf j r1 l hop' _ code key hpd hkey).2.2 u' segs' h').2.1)
    subst hpd_eq
    refine ⟨j, hj, str, fun ms run henv => ?_⟩
    have henv : (ms cl.pos.val).env = E.prog.consts g := henv
    show E.prog.primBsCreateBinOf (E.arch.arg (ms cl.pos.val) 1).toNat = some bsSegs
    rw [arg_of_ri (ms cl.pos.val) calls.ri (by rw [L.arch]; rfl) hr1, main ms run, henv]
    exact ((I.1 g _ hpf j r1 l hop' _ code key hpd hkey).2.2 u segs rfl).2.2 bsSegs hmapM

end BeamcProofs.Top.CutPrim

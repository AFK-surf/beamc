/-
REDS-SITE, the layout half (x86-64, narrow build): at a debit `AluRI Sub r14, imm` (`imm > 0`)
followed by `Jcc Le l` in a program `verify_encoded_layout` accepts, the label `l` exists, no `Label l`
op is placed inside the `jle`'s bytes, and the two encoded instructions are the native reduction
check (`X86Reduction`, `rel32` or `rel8`) from every state at the debit's address. L1's half (a
recorded site is such a pair, `c = imm`) and K2's assembly give `X86OpFacts.redsAt`.
-/
import BeamcProofs.Sim.MachToIsa.VerifyBranchLayoutX86
import BeamcProofs.Sim.MachToIsa.VerifyLocalStraightX86
import BeamcProofs.Sim.MachToIsa.VerifyRetAddrX86
import BeamcProofs.Sim.MachToIsa.X86Reds

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyRedsAtX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyLocalX86 BeamcProofs.Sim.VerifyBranchLayoutX86

/-- **A decoded `sub r14, c; jle rel32` is a reduction check from every state at its address**,
whichever way the branch goes (the slow-path target in range): `x86Reduction8_of`'s `rel32` form. -/
theorem x86Reduction32_of {code : List Std.U8} {s : X86St} {c : Nat} {first second : List Std.U8}
    {opcode : BitVec 8} {imm : List (BitVec 8)} {d0 d1 d2 d3 : BitVec 8} (hsmall : c < 2 ^ 31)
    (hval : x86Imm opcode imm = some (BitVec.ofNat 64 c))
    (hf : X86BytesAt code s.pc first)
    (hd : decodeX86 (first.map (·.bv)) = some ⟨0, true, [opcode], 5, some (.reg 14), imm⟩)
    (hf' : X86BytesAt code (s.pc + first.length) second)
    (hd' : decodeX86 (second.map (·.bv)) = some ⟨0, false, [0x0F, 0x8E], 0, none, [d0, d1, d2, d3]⟩)
    (target : ∃ t, x86Target (s.pc + first.length) second.length (le32val d0 d1 d2 d3) = some t) :
    ∃ taken t, X86Reduction code s c taken t := by
  have hcond := x86_cond_sub .Le (s.r 14) (BitVec.ofNat 64 c) ((s.r 14).sle (BitVec.ofNat 64 c)) rfl
  change x86CondHolds ((s.alu .Sub 14 (BitVec.ofNat 64 c)).adv first.length).flags 14 = some _ at hcond
  have e : (0x80 ||| 14 : BitVec 8) = 0x8E := by decide
  cases taken : (s.r 14).sle (BitVec.ofNat 64 c) with
  | false =>
    rw [taken] at hcond
    exact ⟨false, _, Or.inl ⟨first, second, opcode, imm, d0, d1, d2, d3, hsmall, hval, hf, hd, hf',
      hd', hcond, e ▸ ExecX86.jccNot (cc := 14) (by decide) hcond⟩⟩
  | true =>
    rw [taken] at hcond
    obtain ⟨t, ht⟩ := target
    exact ⟨true, _, Or.inl ⟨first, second, opcode, imm, d0, d1, d2, d3, hsmall, hval, hf, hd, hf',
      hd', hcond, e ▸ ExecX86.jccTaken (cc := 14) (by decide) hcond ht⟩⟩

private theorem decode_nonempty {bs : List Std.U8} {i : X86.Inst}
    (h : X86.decodeX86 (bs.map (·.bv)) = some i) : 0 < bs.length := by
  rcases bs with _ | ⟨b, r⟩
  · revert h; simp [X86.decodeX86]
  · simp

/-- A positive `I32` immediate, sign-extended, is its value. -/
theorem sext_pos (imm : Std.I32) (h0 : 0 < imm.val) :
    imm.bv.signExtend 64 = BitVec.ofNat 64 imm.val.toNat := by
  have hb : imm.val < 2 ^ 31 := by scalar_tac
  apply BitVec.toInt_inj.mp
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofNat']
  change imm.val = _
  rw [Int.toNat_of_nonneg (by omega)]
  symm
  apply Int.bmod_eq_of_le <;> norm_num <;> omega

/-- The debit `AluRI Sub r14 imm` is a local straight op. -/
theorem localStraight_debit (imm : Std.I32) : LocalStraight (.AluRI .Sub 14#u8 imm) :=
  ⟨trivial, [.AluRI .Sub 14#u8 imm], { pc := 0, regs := fun _ => 0, flags := none }, _, rfl,
    MachStep.aluRI rfl (by simp [IsGpr])⟩

/-- **REDS-SITE, layout half** (x86-64, narrow build): a debit `AluRI Sub r14, imm` (`imm > 0`)
at op `k` of function `f` followed by `Jcc Le l`: the label exists, no `Label l` op is placed in the
`jle`'s bytes `[encAddr (k+1), encAddr (k+2))`, and from every state at `encAddr k` the two
instructions are the reduction check of cost `imm` (`rel32`, or `rel8` after relaxation). -/
theorem reds_at {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) (hbk : BranchKind prog wit)
    (hkind : ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
      (j : Nat) (st : encode.verify.Step) (op : mach.MachOp), prog.functions.val[i]? = some f →
      wit.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      EffectOp op → st.kind = encode.verify.STEP_OP)
    (hreg : ∀ (i : Nat) (f : mach.PhysMachFunction) (k : Nat) (op : mach.MachOp),
      prog.functions.val[i]? = some f → f.ops.val[k]? = some op → EffectOp op → EncodedX86 op)
    {f k : Nat} {imm : Std.I32} {l : Std.U32} (hf : f < prog.functions.val.length)
    (h1 : (fnOps prog f)[k]? = some (.AluRI .Sub 14#u8 imm)) (hpos : 0 < imm.val)
    (h2 : (fnOps prog f)[k + 1]? = some (.Jcc .Le l)) :
    (∃ j, LabelAt (fnOps prog f) l j) ∧
    (∀ j, LabelAt (fnOps prog f) l j → ¬ (encAddr out addrs f (k + 1) ≤ encAddr out addrs f j ∧
        encAddr out addrs f j < encAddr out addrs f (k + 1 + 1))) ∧
    ∀ x : X86St, x.pc = encAddr out addrs f k →
      ∃ taken t, X86Reduction out.text.val x imm.val.toNat taken t := by
  have hlab := VerifyBranchLayoutX86.local_jcc_label ht h hw hbk f hf (k + 1) .Le l h2
  obtain ⟨bs, hb, hnext, -, hdeb⟩ := local_straight ht h hw hkind hreg f hf k _
    (by simp [EnvEffectOp]) h1 (localStraight_debit imm)
  have hd := hdeb imm rfl
  obtain ⟨bs2, disp, hb2, hdec2, hnext2, htgt⟩ :=
    VerifyBranchLayoutX86.local_jcc ht h hw hbk f hf (k + 1) .Le l h2
  have hne1 := decode_nonempty hd
  have hfn : prog.functions.val[f]? = some prog.functions.val[f] := List.getElem?_eq_getElem hf
  have hops : fnOps prog f = (prog.functions.val[f]).ops.val := fnOps_of hfn
  have hmono := encAddr_mono ht h hw f _ hfn
  refine ⟨hlab, ?_, ?_⟩
  · intro j hj ⟨hlo, hhi⟩
    have hjl : j < (prog.functions.val[f]).ops.val.length := by
      unfold LabelAt at hj; rw [hops] at hj; exact (List.getElem?_eq_some_iff.mp hj).1
    have hk1 : k + 1 < (prog.functions.val[f]).ops.val.length := by
      rw [hops] at h2; exact (List.getElem?_eq_some_iff.mp h2).1
    rcases Nat.lt_or_ge j (k + 1) with hlt | hge
    · have := hmono j k (by omega) (by omega)
      omega
    · rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · subst heq; unfold LabelAt at hj; rw [hj] at h2; cases h2
      · have := hmono (k + 1 + 1) j (by omega) (by omega)
        have hne2 : 0 < bs2.length := by
          rcases hdec2 with ⟨hd2⟩ | ⟨hd2⟩ <;> exact decode_nonempty hd2
        omega
  · intro x hx
    obtain ⟨j, hj⟩ := hlab
    have hval : x86Imm (immForm imm).1 (immForm imm).2 = some (BitVec.ofNat 64 imm.val.toNat) := by
      rw [x86_immForm, sext_pos imm hpos]
    have hsmall : imm.val.toNat < 2 ^ 31 := by
      have : imm.val < 2 ^ 31 := by scalar_tac
      omega
    have hbx : X86BytesAt out.text.val x.pc bs := by rw [hx]; exact hb
    have hpc : x.pc + bs.length = encAddr out addrs f (k + 1) := by rw [hx, hnext]
    rw [← hpc] at hb2 htgt
    rcases hdec2 with ⟨hd2⟩ | ⟨hd2⟩
    · exact x86Reduction32_of hsmall hval hbx hd hb2 (by simpa [x86BranchOpcode, condX86] using hd2)
        ⟨_, htgt j hj⟩
    · exact x86Reduction8_of hsmall hval hbx hd hb2
        (by simpa [x86Branch8Opcode, condX86] using hd2) ⟨_, htgt j hj⟩

end BeamcProofs.Sim.VerifyRedsAtX86

import BeamcProofs.Top.NativeInstX86
import BeamcProofs.Top.LitValue
import BeamcProofs.Top.ProgCheckedStrict
import BeamcProofs.Sim.F0.CertBridgeLitKinds

/-!
# `LitSees` for the x86-64 instance of a certified run (LIT-VALUE-FROM-VERIFY (1) on the headline)

The second hop's `ConstLiteral` rows read `LitSees st i.prog` (`Top/MachEvInst.lean`): what a
literal's `LeaSym` loads represents the literal in every heap view that reads the constant area.
For the x86-64 instance (`instX86`) it is assembled here from

* `LitSeesOfRun` — the headline-side composition of B3's `litWordRepr_of_check` (the object at the
  literal symbol's linked address represents the literal, given its kinds are covered); B3's
  `litSees_of_run` proves it from the certified run, `DriverAgrees`'s object-literal clause,
  `LinkData` and `LitAreaLoaded` (lead 12-20 07:45; `litSeesOfRun_all`, `Top/Closure.lean`);
* the strict check's reason 69 (`literal_lea_ok`): on x86-64 every literal `LeaSym`'s literal is
  admitted (`lit_admitted = 0`), so its kinds are covered (`LitKindsCovered`, V2 #2003);
* `instX86`'s constants: a literal's `syms` is the linked address of its symbol (`x86SymAddrD`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.General

open BeamcCore.Opt BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top
open BeamcProofs.Top.LitValue (LitKindsCovered)

/-- `lit_admitted_kinds` accepting: `lit_kinds` admits the literal (the key-order check,
reason 89, only refuses more). -/
theorem lit_kinds_of_admitted_kinds {lits : Slice ssa.LitNode} {atoms : Slice String}
    {n : Std.U32}
    (h : BeamcCore.MachVerify.mach_verify.cert.lit_admitted_kinds lits atoms n = ok 0#u16) :
    BeamcCore.MachVerify.mach_verify.cert.lit_kinds lits n = ok 0#u16 := by
  unfold BeamcCore.MachVerify.mach_verify.cert.lit_admitted_kinds at h
  obtain ⟨why, hwhy, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hw : why = 0#u16
  · subst hw; exact hwhy
  · exfalso
    split at h
    · exact hw (Result.ok_injective h)
    · rename_i hne; simp_all

/-- `lit_admitted` accepting: the literal is a pointer literal whose kinds `lit_kinds` admits. -/
theorem lit_kinds_of_admitted {lits : Slice ssa.LitNode} {atoms : Slice String} {n : Std.U32}
    (h : BeamcCore.MachVerify.mach_verify.cert.lit_admitted lits atoms n = ok 0#u16) :
    BeamcCore.MachVerify.mach_verify.cert.lit_kinds lits n = ok 0#u16 := by
  unfold BeamcCore.MachVerify.mach_verify.cert.lit_admitted at h
  obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · exact lit_kinds_of_admitted_kinds h
  · cases Result.ok_injective h

/-- **The kinds of every literal a `LeaSym` names are covered** in a strictly checked x86-64 run
(reason 69, `literal_lea_ok`: its literal is admitted). -/
theorem litKinds_of_strict {st : Stages} {ctx : Slice U64}
    (hstrict : BeamcCore.MachVerify.mach_verify.linear.check_program_strict st.low .LinuxX86_64
      st.mach ctx = .ok (.Ok ()))
    (lowLits : st.low.literals = st.optimized.literals) :
    ∀ (g : Nat) (mf : mach.PhysMachFunction), st.mach.functions.val[g]? = some mf → ∀ (k : Nat) (d : Std.U8) (lit : Std.U32),
      mf.ops.val[k]? = some (.LeaSym d (.Literal lit)) →
      LitKindsCovered (loweredProgram st.optimized st.low) lit.val := by
  intro g mf hmf k d lit hop
  have adm := (Sim.F0.CertBridge.litAdmitted_of_strict hstrict g mf hmf k d lit hop).2
  apply Sim.F0.LitKinds.litKindsCovered_of_ok
  have e : (alloc.vec.Vec.deref (loweredProgram st.optimized st.low).literals) =
      alloc.vec.Vec.deref st.low.literals := by
    simp [loweredProgram, lowLits]
  rw [e]
  exact lit_kinds_of_admitted adm

/-- **Every literal a `LeaSym` names is linked** (`leaSym_instX86`'s `hlinked`). -/
theorem hlinked_of_run {st : Stages} {ctx : Slice U64} {dataAddr : String → Option (BitVec 64)}
    {literals : Mem}
    (hstrict : BeamcCore.MachVerify.mach_verify.linear.check_program_strict st.low .LinuxX86_64
      st.mach ctx = .ok (.Ok ()))
    (lowLits : st.low.literals = st.optimized.literals)
    (run : LitSeesOfRun st dataAddr literals) :
    ∀ (g : Nat) (f : mach.PhysMachFunction), st.mach.functions.val[g]? = some f →
      ∀ (k : Nat) d n, f.ops.val[k]? = some (.LeaSym d (.Literal n)) →
        ∃ a, dataAddr (Sim.symRefName st.mach (.Literal n)) = some a := by
  intro g f hf k d n hk
  obtain ⟨a, ha, -⟩ := run g f hf k d n hk (litKinds_of_strict hstrict lowLits g f hf k d n hk)
  exact ⟨a, ha⟩

/-- **`LitSees` for the x86-64 instance** of a strictly checked run. -/
theorem litSees_instX86 {st : Stages} {img : Image} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {addrs} {bootRet : BitVec 64} {literals : Mem}
    {bifOfKey : Nat → Option (Nat × Nat × Nat)} {dataAddr : String → Option (BitVec 64)}
    {ctx : Slice U64}
    (hstrict : BeamcCore.MachVerify.mach_verify.linear.check_program_strict st.low .LinuxX86_64
      st.mach ctx = .ok (.Ok ()))
    (lowLits : st.low.literals = st.optimized.literals)
    (run : LitSeesOfRun st dataAddr literals) :
    LitSees st (instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog := by
  intro g mf hmf k d lit hop h sees v hv
  have kinds := litKinds_of_strict hstrict lowLits g mf hmf k d lit hop
  obtain ⟨a, ha, repr⟩ := run g mf hmf k d lit hop kinds
  have hsyms : ((instX86 st img out w addrs bootRet literals bifOfKey dataAddr).prog.consts g).syms
      (.Literal lit) = a := by
    simp [instX86, x86ConstsOf, x86SymAddrD, ha]
  have hv' : (BeamcProofs.Opt.Extracted.CoreToFullSsa.literalTable
      (loweredProgram st.optimized st.low))[lit.val]? = some (some v) := by
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink] at hv
    cases e : (BeamcProofs.Opt.Extracted.CoreToFullSsa.literalTable
        (loweredProgram st.optimized st.low))[lit.val]? with
    | none => rw [e] at hv; cases hv
    | some o => rw [e] at hv; simp at hv; rw [hv]
  rw [hsyms]
  exact repr h sees v hv'

end BeamcProofs.Top.General

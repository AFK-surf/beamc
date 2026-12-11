/-
The local ops of the native code as `MachEv` edges (block B2 of the F0 native hop).

A local op of the running function (a straight op, a label, a jump or a conditional branch) is a
`MachStep` of the function's op list. On native code that simulates the op list
(`SimMachToIsa`: `sim_x86_of_layout` from the encoder's `X86Layout`, `sim_a64_of_layout` from
`A64Layout`) its instructions run to a state related to the step's result, and in `MachEv` the
step is one `localOp` edge with an empty trace.

* `isa_local_machEv`: the general form, for any `MachStep` and any simulating ISA.
* `x86_local_machEv` (`X86Match addr`: pc at `addr` of the op index and `RegsRelX86`) and
  `a64_local_machEv` (`A64FusedMatch addr pending`): the two targets.
* `local_movRI_machEv`, `local_movRR_machEv`, `local_aluRI_machEv`, `local_cmpRI_machEv`,
  `local_store_machEv`, `local_load_machEv`, `local_label_machEv`, `local_jmp_machEv`, `local_jccTaken_machEv`,
  `local_jccNot_machEv`: the ops of the F0 sample's three functions, with the state they reach,
  for either target (`sim_x86_of_layout layout` or `sim_a64_of_layout layout` as `sim`).

The function-level relation of the native hop adds the frame, `ctx` and call-site conditions;
these lemmas keep the `MachEv` state's fields other than `m` as they are (`{ s with m := m' }`),
so that relation carries over unchanged.
-/
import BeamcProofs.Sim.MachToIsa.X86Forward
import BeamcProofs.Sim.MachToIsa.A64Forward
import BeamcProofs.Sim.MachEv

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv

section

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
  {runtime : Runtime W} {s : MachEv.State W} {ops : List mach.MachOp}

/-- A local step of the running function, run on native code that simulates its op list, is one
`localOp` edge of `MachEv`: the native run reaches a state related to the step's result. -/
theorem isa_local_machEv {I : LTS} {R : MState → I.St → Prop} {x : I.St} {m' : MState}
    (running : s.outcome = .running) (fn : prog.funcs[s.func]? = some ops)
    (sim : SimMachToIsa (machLTS ops) I R) (related : R s.m x) (step : MachStep ops s.m m') :
    ∃ x', Star I x [] x' ∧ R m' x' ∧ MachEvStep arch abi prog tbl runtime s [] { s with m := m' } := by
  obtain ⟨x', run, related'⟩ := sim.step s.m x related none m' ⟨rfl, step⟩
  exact ⟨x', run, related', .localOp running fn step⟩

theorem x86_local_machEv {code : List Std.U8} {addr : Nat → Nat} {x : X86St} {m' : MState}
    (running : s.outcome = .running) (fn : prog.funcs[s.func]? = some ops)
    (layout : X86Layout ops code addr) (matched : X86Match addr s.m x) (step : MachStep ops s.m m') :
    ∃ x', Star (x86LTS code) x [] x' ∧ X86Match addr m' x' ∧
      MachEvStep arch abi prog tbl runtime s [] { s with m := m' } :=
  isa_local_machEv running fn (sim_x86_of_layout layout) matched step

theorem a64_local_machEv {code : List Std.U8} {addr : Nat → Nat} {pending : Nat → A64PendingMove}
    {x : A64St} {m' : MState}
    (running : s.outcome = .running) (fn : prog.funcs[s.func]? = some ops)
    (layout : A64Layout ops code addr pending) (matched : A64FusedMatch addr pending s.m x)
    (step : MachStep ops s.m m') :
    ∃ x', Star (a64LTS code) x [] x' ∧ A64FusedMatch addr pending m' x' ∧
      MachEvStep arch abi prog tbl runtime s [] { s with m := m' } :=
  isa_local_machEv running fn (sim_a64_of_layout layout) matched step

variable {I : LTS} {R : MState → I.St → Prop} {x : I.St}
  (running : s.outcome = .running) (fn : prog.funcs[s.func]? = some ops)
  (sim : SimMachToIsa (machLTS ops) I R) (related : R s.m x)
include running fn sim related

theorem local_movRI_machEv {d : Std.U8} {imm : Std.U64} (atOp : ops[s.m.pc]? = some (.MovRI d imm))
    (gpr : IsGpr d) :
    ∃ x', Star I x [] x' ∧ R (s.m.set d.val imm.bv).adv x' ∧
      MachEvStep arch abi prog tbl runtime s [] { s with m := (s.m.set d.val imm.bv).adv } :=
  isa_local_machEv running fn sim related (.movRI atOp gpr)

theorem local_movRR_machEv {d r : Std.U8} (atOp : ops[s.m.pc]? = some (.MovRR d r))
    (gprD : IsGpr d) (gprR : IsGpr r) :
    ∃ x', Star I x [] x' ∧ R (s.m.set d.val (s.m.regs r.val)).adv x' ∧
      MachEvStep arch abi prog tbl runtime s [] { s with m := (s.m.set d.val (s.m.regs r.val)).adv } :=
  isa_local_machEv running fn sim related (.movRR atOp gprD gprR)

theorem local_aluRI_machEv {op : mach.AluOp} {d : Std.U8} {imm : Std.I32}
    (atOp : ops[s.m.pc]? = some (.AluRI op d imm)) (gpr : IsGpr d) :
    ∃ x', Star I x [] x' ∧ R (s.m.alu op d.val (s.m.regs d.val) (imm.bv.signExtend 64)).adv x' ∧
      MachEvStep arch abi prog tbl runtime s []
        { s with m := (s.m.alu op d.val (s.m.regs d.val) (imm.bv.signExtend 64)).adv } :=
  isa_local_machEv running fn sim related (.aluRI atOp gpr)

theorem local_cmpRI_machEv {a : Std.U8} {imm : Std.I32} (atOp : ops[s.m.pc]? = some (.CmpRI a imm))
    (gpr : IsGpr a) :
    ∃ x', Star I x [] x' ∧ R (s.m.setFlags (some (s.m.regs a.val, imm.bv.signExtend 64))).adv x' ∧
      MachEvStep arch abi prog tbl runtime s []
        { s with m := (s.m.setFlags (some (s.m.regs a.val, imm.bv.signExtend 64))).adv } :=
  isa_local_machEv running fn sim related (.cmpRI atOp gpr)

theorem local_store_machEv {r b : Std.U8} {off : Std.I32} (atOp : ops[s.m.pc]? = some (.Store r b off))
    (gprR : IsGpr r) (gprB : IsGpr b) :
    ∃ x', Star I x [] x' ∧ R (s.m.store64 r.val b.val off).adv x' ∧
      MachEvStep arch abi prog tbl runtime s [] { s with m := (s.m.store64 r.val b.val off).adv } :=
  isa_local_machEv running fn sim related (.store atOp gprR gprB)

theorem local_load_machEv {d b : Std.U8} {off : Std.I32} (atOp : ops[s.m.pc]? = some (.Load d b off))
    (gprD : IsGpr d) (gprB : IsGpr b) :
    ∃ x', Star I x [] x' ∧ R (s.m.load64 d.val b.val off).adv x' ∧
      MachEvStep arch abi prog tbl runtime s [] { s with m := (s.m.load64 d.val b.val off).adv } :=
  isa_local_machEv running fn sim related (.load atOp gprD gprB)

theorem local_label_machEv {l : Std.U32} (atOp : ops[s.m.pc]? = some (.Label l)) :
    ∃ x', Star I x [] x' ∧ R s.m.adv x' ∧
      MachEvStep arch abi prog tbl runtime s [] { s with m := s.m.adv } :=
  isa_local_machEv running fn sim related (.label atOp)

theorem local_jmp_machEv {l : Std.U32} {k : Nat} (atOp : ops[s.m.pc]? = some (.Jmp l))
    (target : LabelAt ops l k) :
    ∃ x', Star I x [] x' ∧ R (s.m.goto k) x' ∧
      MachEvStep arch abi prog tbl runtime s [] { s with m := s.m.goto k } :=
  isa_local_machEv running fn sim related (.jmp atOp target)

theorem local_jccTaken_machEv {c : mach.Cond} {l : Std.U32} {k : Nat}
    (atOp : ops[s.m.pc]? = some (.Jcc c l)) (holds : s.m.condition c = some true)
    (target : LabelAt ops l k) :
    ∃ x', Star I x [] x' ∧ R (s.m.goto k) x' ∧
      MachEvStep arch abi prog tbl runtime s [] { s with m := s.m.goto k } :=
  isa_local_machEv running fn sim related (.jccTaken atOp holds target)

theorem local_jccNot_machEv {c : mach.Cond} {l : Std.U32}
    (atOp : ops[s.m.pc]? = some (.Jcc c l)) (fails : s.m.condition c = some false) :
    ∃ x', Star I x [] x' ∧ R s.m.adv x' ∧
      MachEvStep arch abi prog tbl runtime s [] { s with m := s.m.adv } :=
  isa_local_machEv running fn sim related (.jccNot atOp fails)

end

end BeamcProofs.Sim

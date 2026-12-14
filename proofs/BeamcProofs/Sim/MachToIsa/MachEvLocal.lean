/-
The local ops of the native code as `MachEv` edges (block B2 of the F0 native hop).

A local op of the running function (a straight op, a label, a jump or a conditional branch) is a
`MachStep` of the function's op list. On native code laid out for it (B3's `X86LocalLayout` /
`A64LocalLayout`, at an op the layout owns) its instructions run, instruction by instruction inside
the op's bytes (`RunWithin`, each step the only one from its state), to a state matched to the
step's result (`x86_local_step_of_localLayout` / `a64_local_step_of_localLayout`), and in `MachEv`
the step is one `localOp` edge with an empty trace.

* `isa_local_machEv`: the general form, for any `MachStep` and any native run `Run` that a local
  step provider (`sim`) gives.
* `x86_local_machEv` (`X86Match addr`: pc at `addr` of the op index and `RegsRelX86`) and
  `a64_local_machEv` (`A64FusedMatch addr pending`): the two targets, from a local layout.
* `local_movRI_machEv`, `local_movRR_machEv`, `local_aluRI_machEv`, `local_cmpRI_machEv`,
  `local_store_machEv`, `local_load_machEv`, `local_label_machEv`, `local_jmp_machEv`, `local_jccTaken_machEv`,
  `local_jccNot_machEv`: the ops of the F0 sample's three functions, with the state they reach,
  for either target.

The function-level relation of the native hop adds the frame, `ctx` and call-site conditions;
these lemmas keep the `MachEv` state's fields other than `m` as they are (`{ s with m := m' }`),
so that relation carries over unchanged.
-/
import BeamcProofs.Sim.MachToIsa.LocalForward
import BeamcProofs.Sim.MachEv

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv

section

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
  {runtime : Runtime W} {s : MachEv.State W} {ops : List mach.MachOp}

/-- A local step of the running function, run on native code that simulates it (`sim`: every
local step from `s.m` has a native run to a related state), is one `localOp` edge of `MachEv`. -/
theorem isa_local_machEv {St : Type} {Run : St → St → Prop} {R : MState → St → Prop} {x : St}
    {m' : MState} (running : s.outcome = .running) (fn : prog.funcs[s.func]? = some ops)
    (sim : ∀ m', MachStep ops s.m m' → ∃ x', Run x x' ∧ R m' x') (step : MachStep ops s.m m')
    (kept : HeapLimitKept abi s m') :
    ∃ x', Run x x' ∧ R m' x' ∧ MachEvStep arch abi prog tbl runtime s [] { s with m := m' } := by
  obtain ⟨x', run, related'⟩ := sim m' step
  exact ⟨x', run, related', .localOp running fn step kept⟩

theorem x86_local_machEv {code : List Std.U8} {addr : Nat → Nat} {own : Nat → Prop} {x : X86St}
    {m' : MState} (running : s.outcome = .running) (fn : prog.funcs[s.func]? = some ops)
    (layout : X86LocalLayout ops code addr own) (owned : own s.m.pc)
    (matched : X86Match addr s.m x) (step : MachStep ops s.m m') (kept : HeapLimitKept abi s m') :
    ∃ x', RunWithin (x86LTS (code.take (localEnd addr s.m.pc))) X86St.pc (addr s.m.pc) (localEnd addr s.m.pc) x x' ∧
      X86Match addr m' x' ∧ MachEvStep arch abi prog tbl runtime s [] { s with m := m' } :=
  isa_local_machEv running fn (fun _ st => x86_local_step_of_localLayout layout owned matched st)
    step kept

theorem a64_local_machEv {code : List Std.U8} {addr : Nat → Nat} {pending : Nat → A64PendingMove}
    {own : Nat → Prop} {x : A64St} {m' : MState}
    (running : s.outcome = .running) (fn : prog.funcs[s.func]? = some ops)
    (layout : A64LocalLayout ops code addr pending own) (owned : own s.m.pc)
    (matched : A64FusedMatch addr pending s.m x) (step : MachStep ops s.m m')
    (kept : HeapLimitKept abi s m') :
    ∃ x', RunWithin (a64LTS code) A64St.pc (addr s.m.pc) (localEnd addr s.m.pc) x x' ∧
      A64FusedMatch addr pending m' x' ∧ MachEvStep arch abi prog tbl runtime s [] { s with m := m' } :=
  isa_local_machEv running fn (fun _ st => a64_local_step_of_localLayout layout owned matched st)
    step kept

variable {St : Type} {Run : St → St → Prop} {R : MState → St → Prop} {x : St}
  (running : s.outcome = .running) (fn : prog.funcs[s.func]? = some ops)
  (sim : ∀ m', MachStep ops s.m m' → ∃ x', Run x x' ∧ R m' x')
include running fn sim

theorem local_movRI_machEv {d : Std.U8} {imm : Std.U64} (atOp : ops[s.m.pc]? = some (.MovRI d imm))
    (gpr : IsGpr d) :
    ∃ x', Run x x' ∧ R (s.m.set d.val imm.bv).adv x' ∧
      MachEvStep arch abi prog tbl runtime s [] { s with m := (s.m.set d.val imm.bv).adv } :=
  isa_local_machEv running fn sim (.movRI atOp gpr) (.of_mem (by first | rfl | simp [MState.adv, MState.set, MState.setFlags, MState.load64, MState.goto]))

theorem local_movRR_machEv {d r : Std.U8} (atOp : ops[s.m.pc]? = some (.MovRR d r))
    (gprD : IsGpr d) (gprR : IsGpr r) :
    ∃ x', Run x x' ∧ R (s.m.set d.val (s.m.regs r.val)).adv x' ∧
      MachEvStep arch abi prog tbl runtime s [] { s with m := (s.m.set d.val (s.m.regs r.val)).adv } :=
  isa_local_machEv running fn sim (.movRR atOp gprD gprR) (.of_mem (by first | rfl | simp [MState.adv, MState.set, MState.setFlags, MState.load64, MState.goto]))

theorem local_aluRI_machEv {op : mach.AluOp} {d : Std.U8} {imm : Std.I32}
    (atOp : ops[s.m.pc]? = some (.AluRI op d imm)) (gpr : IsGpr d) :
    ∃ x', Run x x' ∧ R (s.m.alu op d.val (s.m.regs d.val) (imm.bv.signExtend 64)).adv x' ∧
      MachEvStep arch abi prog tbl runtime s []
        { s with m := (s.m.alu op d.val (s.m.regs d.val) (imm.bv.signExtend 64)).adv } :=
  isa_local_machEv running fn sim (.aluRI atOp gpr) (.of_mem (by first | rfl | simp [MState.adv, MState.set, MState.setFlags, MState.load64, MState.goto]))

theorem local_cmpRI_machEv {a : Std.U8} {imm : Std.I32} (atOp : ops[s.m.pc]? = some (.CmpRI a imm))
    (gpr : IsGpr a) :
    ∃ x', Run x x' ∧ R (s.m.setFlags (some (s.m.regs a.val, imm.bv.signExtend 64))).adv x' ∧
      MachEvStep arch abi prog tbl runtime s []
        { s with m := (s.m.setFlags (some (s.m.regs a.val, imm.bv.signExtend 64))).adv } :=
  isa_local_machEv running fn sim (.cmpRI atOp gpr) (.of_mem (by first | rfl | simp [MState.adv, MState.set, MState.setFlags, MState.load64, MState.goto]))

theorem local_store_machEv {r b : Std.U8} {off : Std.I32} (atOp : ops[s.m.pc]? = some (.Store r b off))
    (gprR : IsGpr r) (gprB : IsGpr b) (kept : HeapLimitKept abi s (s.m.store64 r.val b.val off).adv) :
    ∃ x', Run x x' ∧ R (s.m.store64 r.val b.val off).adv x' ∧
      MachEvStep arch abi prog tbl runtime s [] { s with m := (s.m.store64 r.val b.val off).adv } :=
  isa_local_machEv running fn sim (.store atOp gprR gprB) kept

theorem local_load_machEv {d b : Std.U8} {off : Std.I32} (atOp : ops[s.m.pc]? = some (.Load d b off))
    (gprD : IsGpr d) (gprB : IsGpr b) :
    ∃ x', Run x x' ∧ R (s.m.load64 d.val b.val off).adv x' ∧
      MachEvStep arch abi prog tbl runtime s [] { s with m := (s.m.load64 d.val b.val off).adv } :=
  isa_local_machEv running fn sim (.load atOp gprD gprB) (.of_mem (by first | rfl | simp [MState.adv, MState.set, MState.setFlags, MState.load64, MState.goto]))

theorem local_label_machEv {l : Std.U32} (atOp : ops[s.m.pc]? = some (.Label l)) :
    ∃ x', Run x x' ∧ R s.m.adv x' ∧
      MachEvStep arch abi prog tbl runtime s [] { s with m := s.m.adv } :=
  isa_local_machEv running fn sim (.label atOp) (.of_mem (by first | rfl | simp [MState.adv, MState.set, MState.setFlags, MState.load64, MState.goto]))

theorem local_jmp_machEv {l : Std.U32} {k : Nat} (atOp : ops[s.m.pc]? = some (.Jmp l))
    (target : LabelAt ops l k) :
    ∃ x', Run x x' ∧ R (s.m.goto k) x' ∧
      MachEvStep arch abi prog tbl runtime s [] { s with m := s.m.goto k } :=
  isa_local_machEv running fn sim (.jmp atOp target) (.of_mem (by first | rfl | simp [MState.adv, MState.set, MState.setFlags, MState.load64, MState.goto]))

theorem local_jccTaken_machEv {c : mach.Cond} {l : Std.U32} {k : Nat}
    (atOp : ops[s.m.pc]? = some (.Jcc c l)) (holds : s.m.condition c = some true)
    (target : LabelAt ops l k) :
    ∃ x', Run x x' ∧ R (s.m.goto k) x' ∧
      MachEvStep arch abi prog tbl runtime s [] { s with m := s.m.goto k } :=
  isa_local_machEv running fn sim (.jccTaken atOp holds target) (.of_mem (by first | rfl | simp [MState.adv, MState.set, MState.setFlags, MState.load64, MState.goto]))

theorem local_jccNot_machEv {c : mach.Cond} {l : Std.U32}
    (atOp : ops[s.m.pc]? = some (.Jcc c l)) (fails : s.m.condition c = some false) :
    ∃ x', Run x x' ∧ R s.m.adv x' ∧
      MachEvStep arch abi prog tbl runtime s [] { s with m := s.m.adv } :=
  isa_local_machEv running fn sim (.jccNot atOp fails) (.of_mem (by first | rfl | simp [MState.adv, MState.set, MState.setFlags, MState.load64, MState.goto]))

end

end BeamcProofs.Sim

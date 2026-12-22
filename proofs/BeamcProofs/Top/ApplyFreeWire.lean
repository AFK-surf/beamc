import BeamcProofs.Top.ApplyFreeReach
import BeamcProofs.Top.ProgCheckedStrict
import BeamcProofs.Top.ProgCheckedExports
import BeamcProofs.Sim.F0.TailFun

/-!
# `ApplyFree` at the applied fun of a certified run (APPLY-VIA-CALLFUN-MACH step 5)

What `tail_fun_top` (#2020) asks of the fun a closure call applies, `notLegacy` and `notApplyFun`,
holds at every state a certified run reaches:
* `programExt_lowOf_applyFree`: the certified run's lowered program (`programExt (lowOf st)`)
  meets `Program.ApplyFree` over the core's atom names (`lowOf st` keeps the core's literal pool,
  records and atom table: no optimizer in the certified build);
* `atomName_coreNames`: the Mach program's atom names are the core's (`InstVals.atomName`,
  `atomsEq_of_compileSpec`);
* `tailFun_premises`: at an `ApplyFree` state, the fun a `callClosure` row reads is `ApplyFree`, so
  `applyFun_premises` gives both premises;
* `tailFun_premises_of_boot`: from a `BootArgs` start or an `ExportBoot` entry (its arguments and
  mailbox `ApplyFree`, the closed-world premise), along `Reach`; both ask `StartsApplyFree` of the
  world they start in.

The premises left, all named: `TraceOk` of every step (R-RT-BIF-GATE), `StartsApplyFree` at the
world of the start (R-RT-BIF-APPLYFREE: every start, a spawned or user-I/O one too) and, for a
spawned or user-I/O start, its arguments and mailbox `ApplyFree`, the same closed-world
multi-process premise about what other processes hand over.
-/

namespace BeamcProofs.Top.ApplyFreeWire

open Aeneas Aeneas.Std
open BeamcCore.Opt BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Sim.ApplyFree
open BeamcProofs.Top.ApplyFreeLiterals
open BeamcProofs.Top.ApplyFreeProgram
open BeamcProofs.Top.ApplyFreeInit
open BeamcProofs.Top.ApplyFreeReach
open BeamcProofs.Top.General (lowOf)

/-- **The certified run's lowered program is `ApplyFree`** over the core's atom names: `lowOf st`
has the optimized program's literal pool and records, which are the core's
(`optimized_eq_core`), and the narrow check accepted the core (`CompileSpec.narrow`). -/
theorem programExt_lowOf_applyFree {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    {external : FullMachine.Exports} {funIndex : Option FunIndexTable} {code : FullSsa.Program}
    (built : programExt (lowOf st) external funIndex = some code) :
    Program.ApplyFree (coreNames st.core) code := by
  have hq : st.optimized = st.core := General.optimized_eq_core compiled.optimized cert
  have narrow : BeamcCore.Lift.ssa.program.check_narrow st.beam st.core true = Result.ok (.Ok ()) := by
    have h := compiled.narrow
    rw [cert] at h
    exact h
  have hl : literalTable (lowOf st) = literalTable st.core :=
    literalTable_congr (by simp [lowOf, Top.loweredProgram, hq]) (by simp [lowOf, Top.loweredProgram, hq])
  refine programExt_applyFree_of (fun i v hv => literal_applyFree narrow i v ?_) built
  simp only [programLink] at hv ⊢
  rw [hl] at hv
  exact hv

/-- **The Mach program reads the core's atom names** (a certified run: one atom table along the
pipeline, `atomsEq_of_compileSpec`). -/
theorem atomName_coreNames {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target}
    {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    {atomName : Nat → String} (hatom : ∀ n, atomName n = st.mach.atom_table.val.getD n "") :
    ∀ n, atomName n = coreNames st.core n := by
  intro n
  obtain ⟨hm, hl, ho⟩ := General.atomsEq_of_compileSpec compiled cert
  rw [hatom, hm, hl, ho]
  simp [coreNames, alloc.vec.Vec.deref]

variable {World : Type} {names : Nat → String}

/-- **The fun a closure call applies meets `tail_fun_top`'s `notLegacy` / `notApplyFun`** at an
`ApplyFree` state of an `ApplyFree` program, over a Mach atom table that agrees with `names`. -/
theorem tailFun_premises {code : Program} (hcode : Program.ApplyFree names code)
    {ok : World → Prop} {t : State World} (ht : State.ApplyFree names ok t) {fo : Operand} {args : List Operand}
    {mode : CallMode}
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.callClosure fo args mode)))
    {fv : FullVal} (rf : fo.read t.frame.regs = some fv)
    {atomName : Nat → String} (agree : ∀ n, atomName n = names n) (arity : Nat) :
    (∀ e caps, fv ≠ .fn (.legacy e) caps) ∧
    (∀ m f caps, fv = .fn (.exported m f arity) caps →
      ¬ (atomName m = "erlang" ∧ atomName f = "apply" ∧ (arity = 2 ∨ arity = 3))) := by
  have hb := hcode _ _ _ row
  simp only [Block.ApplyFree, Term.ApplyFree] at hb
  exact applyFun_premises (read_of_state ht hb.1 rf) agree arity

/-- **Along a run from an `ApplyFree` start**, every closure call meets both premises. -/
theorem tailFun_premises_of_reach {runtime : Runtime World}
    {ok : World → Prop} (hw : WorldStoreApplyFree names runtime ok) {code : Program}
    (hcode : Program.ApplyFree names code) {s u : State World} (hs : State.ApplyFree names ok s) (hr : Reach names runtime code s u)
    {fo : Operand} {args : List Operand} {mode : CallMode}
    (row : (code.blocks u.frame.point.modAtom)[u.frame.point.pc]? =
      some (.control (.callClosure fo args mode)))
    {fv : FullVal} (rf : fo.read u.frame.regs = some fv)
    {atomName : Nat → String} (agree : ∀ n, atomName n = names n) (arity : Nat) :
    (∀ e caps, fv ≠ .fn (.legacy e) caps) ∧
    (∀ m f caps, fv = .fn (.exported m f arity) caps →
      ¬ (atomName m = "erlang" ∧ atomName f = "apply" ∧ (arity = 2 ∨ arity = 3))) :=
  tailFun_premises hcode (reach_applyFree hw hcode hs hr) row rf agree arity

/-- **A certified run from a `BootArgs` start** (the root process's argv): every closure call of
every reachable state meets `tail_fun_top`'s `notLegacy` / `notApplyFun` over the Mach program's
atom names. The premise on the start is `StartsApplyFree` at its world: beamrt itself stored no such
term before the root process's first entry (`bootArgs_start_applyFree` has the rest). -/
theorem tailFun_premises_of_bootArgs {mode : Std.U64} {raw : List (Slice Std.U8)}
    {target : Target} {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    {external : FullMachine.Exports} {funIndex : Option FunIndexTable} {code : FullSsa.Program}
    (built : programExt (lowOf st) external funIndex = some code)
    {atomName : Nat → String} (hatom : ∀ n, atomName n = st.mach.atom_table.val.getD n "")
    {runtime : Runtime World}
    {funs : FunSignatures} {bargs : List FullVal} {process : Process World}
    (boot : BootArgs funs bargs process)
    (starts : StartsApplyFree (coreNames st.core) runtime process.world) (point : Point) {u : State World}
    (hr : Reach (coreNames st.core) runtime code (State.initial point process bargs) u)
    {fo : Operand} {args : List Operand} {mode' : CallMode}
    (row : (code.blocks u.frame.point.modAtom)[u.frame.point.pc]? =
      some (.control (.callClosure fo args mode')))
    {fv : FullVal} (rf : fo.read u.frame.regs = some fv) (arity : Nat) :
    (∀ e caps, fv ≠ .fn (.legacy e) caps) ∧
    (∀ m f caps, fv = .fn (.exported m f arity) caps →
      ¬ (atomName m = "erlang" ∧ atomName f = "apply" ∧ (arity = 2 ∨ arity = 3))) :=
  let ⟨_, hw, hok⟩ := starts
  tailFun_premises_of_reach hw (programExt_lowOf_applyFree compiled cert built)
    (bootArgs_start_applyFree boot point hok) hr row rf (atomName_coreNames compiled cert hatom) arity

/-- **A certified run from an `ExportBoot` entry** (a spawned or user-I/O start): as
`tailFun_premises_of_bootArgs`, with the entry's arguments and mailbox `ApplyFree` as the
closed-world premise (`boot_applyFree`; `peeked = none` is META-LOAD `entered_fresh`). -/
theorem tailFun_premises_of_exportBoot {mode : Std.U64} {raw : List (Slice Std.U8)}
    {target : Target} {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) (cert : certified mode = true)
    {external : FullMachine.Exports} {funIndex : Option FunIndexTable} {code : FullSsa.Program}
    (built : programExt (lowOf st) external funIndex = some code)
    {atomName : Nat → String} (hatom : ∀ n, atomName n = st.mach.atom_table.val.getD n "")
    {runtime : Runtime World}
    {St : Type} {pc : St → Nat} {ret : St → BitVec 64} {funs : FunSignatures} {bootRet : BitVec 64}
    {isa : Nat → List FullVal → Process World → St → Prop}
    (b : ExportBoot St World pc ret funs bootRet isa) {entry : Nat} {bargs : List FullVal}
    {process : Process World} {s : St} (hent : b.entered entry bargs process s)
    (starts : StartsApplyFree (coreNames st.core) runtime process.world) (point : Point)
    (ha : ∀ a ∈ bargs, a.ApplyFree (coreNames st.core))
    (hm : ∀ m ∈ process.mailbox.messages, m.value.ApplyFree (coreNames st.core)) {u : State World}
    (hr : Reach (coreNames st.core) runtime code (State.initial point process bargs) u)
    {fo : Operand} {args : List Operand} {mode' : CallMode}
    (row : (code.blocks u.frame.point.modAtom)[u.frame.point.pc]? =
      some (.control (.callClosure fo args mode')))
    {fv : FullVal} (rf : fo.read u.frame.regs = some fv) (arity : Nat) :
    (∀ e caps, fv ≠ .fn (.legacy e) caps) ∧
    (∀ m f caps, fv = .fn (.exported m f arity) caps →
      ¬ (atomName m = "erlang" ∧ atomName f = "apply" ∧ (arity = 2 ∨ arity = 3))) :=
  let ⟨_, hw, hok⟩ := starts
  tailFun_premises_of_reach hw (programExt_lowOf_applyFree compiled cert built)
    (boot_applyFree b hent point ha hm hok) hr row rf (atomName_coreNames compiled cert hatom) arity

end BeamcProofs.Top.ApplyFreeWire

import BeamcProofs.Sim.F0.WitnessStF0
import BeamcProofs.Top.F0.LinksWitness
import BeamcProofs.Top.F0.LinkAny
import BeamcProofs.SsaSym.Typed
import BeamcProofs.Top.F0.Compose

/-!
# F0-BOOT, the lowered side: the entry of a call is a certified function's base

`BootStart` (`Top/F0/Compose.lean`) relates a booted native state to a `MachEv` boot state of a
function `g` with certificate `fc` (`certS`, #1155), and needs the lowered entry of the call to be
that function's base, `⟨fc.modAtom, fc.base⟩`, with as many arguments as `fc` has entry
parameters (`BootOk.count`). This file proves that half on the F0 run (G3 / G4 of F0-BOOT):

* `programExt_exports_none`: a name the program does not export resolves through the imports;
* `f0_exportId_cases`: the run's lowered program exports `f0:module_info/1`, `f0:module_info/0` and
  `f0:f/0` (atoms: 31 `f0`, 33 `module_info`, 32 `f`), nothing else;
* `f0_entry_cert`: every call with a lowered entry starts a function of `certS` at its base, with
  the arity of its entry parameters;
* `f0_entry_at`: the lowered entry is the same under every linkage (`LinkAny.f0LoweredAt L`): the
  imports fill only names the program does not export, and never with a function.

The native half (which function the image entry starts, and the `MachEv` boot state there) is
Front B's (G1 / G2).
-/

namespace BeamcProofs.Top.F0.BootEntry

open Aeneas Aeneas.Std
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt programLink programLink_exportId)
open BeamcProofs.Sim.MachRel (FuncCert)
open BeamcProofs.Sim.F0.WitnessStF0 (pS certS fcA fcB fcC fnA fnB fnC functions_eq)
open BeamcProofs.Top (linkExternal)
open BeamcProofs.Top.F0.RunData (f0Link)
open BeamcProofs.Top.F0.LinksWitness (f0Lowered f0_lowLinks)

/-- A name the program does not export resolves through the imports. -/
theorem programExt_exports_none {p : ssa.SsaProgram} {ext : Exports} {q : FullSsa.Program}
    (built : programExt (funIndex := none) p ext = some q) {m n a : Nat}
    (unexported : (programLink (funIndex := none) p).exportId m n a = none) : q.exports m n a = ext m n a := by
  unfold programExt at built
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at built
  obtain ⟨code, -, rfl⟩ := built
  dsimp only
  split <;> simp_all

/-- A name the program exports resolves the same whatever the imports. -/
theorem programExt_exports_congr {p : ssa.SsaProgram} {e e' : Exports} {q q' : FullSsa.Program}
    (built : programExt (funIndex := none) p e = some q) (built' : programExt (funIndex := none) p e' = some q') {m n a : Nat}
    {id : ssa.FuncId} (found : (programLink (funIndex := none) p).exportId m n a = some id) :
    q.exports m n a = q'.exports m n a := by
  unfold programExt at built built'
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at built built'
  obtain ⟨code, -, rfl⟩ := built
  obtain ⟨code', -, rfl⟩ := built'
  dsimp only
  simp only [found]

/-- The run's lowered program's export table. -/
theorem pS_exports :
    pS.exports.val.map (fun (m, n, a, id) => (m.val, n.val, a.val, id.val)) =
      [(31, 33, 1, 2), (31, 33, 0, 1), (31, 32, 0, 0)] := by
  decide

/-- The names the run's lowered program exports. -/
theorem f0_exportId_cases {m n a : Nat} {id : ssa.FuncId}
    (found : (programLink (funIndex := none) pS).exportId m n a = some id) :
    (m = 31 ∧ n = 33 ∧ a = 1) ∨ (m = 31 ∧ n = 33 ∧ a = 0) ∨ (m = 31 ∧ n = 32 ∧ a = 0) := by
  rw [programLink_exportId] at found
  obtain ⟨⟨m', n', a', id'⟩, mem, hit⟩ := List.exists_of_findSome?_eq_some found
  have listed := List.mem_map_of_mem (f := fun (x : Std.U32 × Std.U32 × Std.U32 × ssa.FuncId) =>
    (x.1.val, x.2.1.val, x.2.2.1.val, x.2.2.2.val)) mem
  rw [pS_exports] at listed
  have same : m'.val = m ∧ n'.val = n ∧ a'.val = a := by
    by_contra differ
    simp only [differ, ite_false] at hit
    cases hit
  obtain ⟨rfl, rfl, rfl⟩ := same
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at listed
  omega

/-- `e` is the entry `pc` of a function. -/
def isFunctionAt : Export → Nat → Bool
  | .function p, pc => p == pc
  | _, _ => false

theorem f0_exports_mi1 : isFunctionAt (f0Lowered.exports 31 33 1) 8 = true := by decide
theorem f0_exports_mi0 : isFunctionAt (f0Lowered.exports 31 33 0) 4 = true := by decide
theorem f0_exports_f0 : isFunctionAt (f0Lowered.exports 31 32 0) 0 = true := by decide

theorem pc_of_isFunctionAt {e : Export} {pc pc' : Nat} (at_ : e = .function pc)
    (is : isFunctionAt e pc' = true) : pc = pc' := by
  subst at_
  simpa [isFunctionAt] using is

theorem certS_2 : certS.funcs 2 = some { fcC with fn := fnC } := by
  simp only [certS, functions_eq]; rfl
theorem certS_1 : certS.funcs 1 = some { fcB with fn := fnB } := by
  simp only [certS, functions_eq]; rfl
theorem certS_0 : certS.funcs 0 = some { fcA with fn := fnA } := by
  simp only [certS, functions_eq]; rfl

/-- No entry parameters, no arguments: nothing is in the registers. -/
theorem regsTyped_nil {f : ssa.SsaFunction} {args : List FullVal} (none_ : args.length = 0) :
    SsaSym.RegsTyped f [] (fun n => args[n]?) := by
  intro id x read
  rw [List.length_eq_zero_iff] at none_
  subst none_
  simp [Opt.Extracted.CoreToFullSsa.operand, FullSsa.Operand.read] at read

/-- One `Term` entry parameter and one accepted argument. -/
theorem regsTyped_one {f : ssa.SsaFunction} {args : List FullVal} (one : args.length = 1)
    (accepted : args.all (CallRep.accepts .term) = true)
    (term : f.val_types.val[0]? = some .Term) :
    SsaSym.RegsTyped f [0#u32] (fun n => args[n]?) := by
  intro id x read
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp one
  by_cases zero : id = 0#u32
  · subst zero
    simp [Opt.Extracted.CoreToFullSsa.operand, Opt.Extracted.CoreToFullSsa.slot,
      FullSsa.Operand.read, List.idxOf?] at read
    subst read
    refine ⟨.Term, term, ?_⟩
    simp only [List.all_cons, List.all_nil, Bool.and_true] at accepted
    cases v <;> simp_all [SsaSym.ReprOf, CallRep.accepts]
  · have other : ¬ 0#u32 = id := fun h => zero h.symm
    simp [Opt.Extracted.CoreToFullSsa.operand, Opt.Extracted.CoreToFullSsa.slot,
      FullSsa.Operand.read, List.idxOf?, other] at read

theorem fnC_param : fnC.val_types.val[0]? = some .Term := rfl

/-- **F0-BOOT, the lowered side (G3 / G4).** A call with a lowered entry starts a certified function
at its base, with as many arguments as the function has entry parameters. -/
theorem f0_entry_cert {call : ExportedCall} {point : Point}
    (entered : call.entry f0Lowered = some point) :
    ∃ g fc, certS.funcs g = some fc ∧ point = ⟨fc.modAtom, fc.base⟩ ∧
      call.args.length = fc.entry.length ∧
      SsaSym.RegsTyped fc.fn fc.entry (fun n => call.args[n]?) := by
  unfold ExportedCall.entry at entered
  split at entered
  · rename_i accepted
    split at entered
    · rename_i pc exported
      cases entered
      cases found : (programLink (funIndex := none) pS).exportId call.modAtom call.funAtom call.args.length with
      | none =>
        rw [programExt_exports_none f0_lowLinks found] at exported
        simp only [linkExternal] at exported
        split at exported <;> cases exported
      | some id =>
        rcases f0_exportId_cases found with ⟨hm, hn, ha⟩ | ⟨hm, hn, ha⟩ | ⟨hm, hn, ha⟩
        · rw [hm, hn, ha] at exported
          have := pc_of_isFunctionAt exported f0_exports_mi1
          subst this
          exact ⟨2, _, certS_2, by rw [hm]; rfl, by rw [ha]; rfl,
            regsTyped_one ha accepted fnC_param⟩
        · rw [hm, hn, ha] at exported
          have := pc_of_isFunctionAt exported f0_exports_mi0
          subst this
          exact ⟨1, _, certS_1, by rw [hm]; rfl, by rw [ha]; rfl, regsTyped_nil ha⟩
        · rw [hm, hn, ha] at exported
          have := pc_of_isFunctionAt exported f0_exports_f0
          subst this
          exact ⟨0, _, certS_0, by rw [hm]; rfl, by rw [ha]; rfl, regsTyped_nil ha⟩
    · cases entered
  · cases entered

/-- **The lowered entry under any linkage** is the run's: `f0LoweredAt L` and `f0Lowered` differ
only in the imports, which fill names the program does not export, and never with a function. -/
theorem f0_entry_at {L : Frontend.Linkage} {call : ExportedCall} {point : Point}
    (entered : call.entry (LinkAny.f0LoweredAt L) = some point) :
    call.entry f0Lowered = some point := by
  unfold ExportedCall.entry at entered ⊢
  split at entered
  · rename_i accepted
    simp only [accepted, ↓reduceIte]
    split at entered
    · rename_i pc exported
      cases entered
      cases found : (programLink (funIndex := none) pS).exportId call.modAtom call.funAtom call.args.length with
      | none =>
        rw [programExt_exports_none (LinkAny.f0_lowLinks_at L) found] at exported
        simp only [linkExternal] at exported
        split at exported <;> cases exported
      | some id =>
        rw [programExt_exports_congr (LinkAny.f0_lowLinks_at L) f0_lowLinks found] at exported
        rw [exported]
    · cases entered
  · cases entered

section Native

open BeamcProofs.Sim (LaneRepr)
open BeamcProofs.Sim.MachEv (heapView ArgsRepr Init Arch)
open BeamcProofs.Sim.F0.WitnessStF0 (abiS progS thunkOfS unpackS exportOfS)

variable {World : Type} {isa : Spec.Mach.LTS} {reds : BeamcProofs.Sim.RedsBackend isa.St}
  {model : NativeModel isa.St World} {obj : Image}

/-- **F0-BOOT, the native side** (Front B, G1 / G2): a booted native state of a call whose lowered
entry is the base of certified function `g` is related, with nothing owed, to a `MachEv` boot
state of `g` whose argument registers hold the call's arguments, with the process's world and
mailbox. What `BootOk` needs besides `count` and `typed`, which the lowered side gives
(`f0_entry_cert`). -/
abbrev BootNative (er : BitVec 64) {lits : BeamcProofs.Sim.ConstArea}
    (outer : FirstHop isa reds model obj abiS (progS er lits) thunkOfS unpackS exportOfS) : Prop :=
  ∀ call process native, model.boot obj call process native → ∀ g fc, certS.funcs g = some fc →
    call.entry f0Lowered = some ⟨fc.modAtom, fc.base⟩ →
    ∃ s0, outer.related native s0 [] ∧ Init Arch.x86 abiS (progS er lits) g s0 ∧
      (∀ (j : Nat) id r v, fc.entry[j]? = some id → Arch.x86.cArgs[j]? = some r →
        call.args[j]? = some v →
        ∃ ty, SsaSym.TyIs fc.fn id ty ∧ LaneRepr (heapView Arch.x86 (progS er lits) s0) ty (s0.m.regs r) v) ∧
      s0.proc.world = process.world ∧
      ArgsRepr (heapView Arch.x86 (progS er lits) s0) s0.proc.mailbox
        (process.mailbox.messages.map (·.value))

/-- `BootStart` on F0 from its native side: the lowered side is `f0_entry_cert`. -/
theorem bootStart_of_native
    {er : BitVec 64} {lits : BeamcProofs.Sim.ConstArea}
    {outer : FirstHop isa reds model obj abiS (progS er lits) thunkOfS unpackS exportOfS}
    (native : BootNative er outer) :
    BootStart model obj abiS (progS er lits) certS f0Lowered thunkOfS unpackS exportOfS outer := by
  intro call process booted_native booted point entered
  obtain ⟨g, fc, hfc, rfl, count, typed⟩ := f0_entry_cert entered
  obtain ⟨s0, related, init, args, world, mailbox⟩ :=
    native call process booted_native booted g fc hfc entered
  have hfunc : s0.func = g := init.1
  -- F0's functions take at most one parameter, all in argument registers (`certS_cases`)
  have small : fc.entry.length ≤ Arch.x86.cArgs.length := by
    rcases BeamcProofs.Sim.F0.WitnessStF0.certS_cases hfc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      decide
  have args' : ∀ (j : Nat) id v, fc.entry[j]? = some id → call.args[j]? = some v →
      ∃ ty, SsaSym.TyIs fc.fn id ty ∧
        LaneRepr (heapView Arch.x86 (progS er lits) s0) ty (Sim.MachEv.argWord Arch.x86 abiS s0 j) v := by
    intro j id v hid hv
    have hj : j < Arch.x86.cArgs.length :=
      lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hid).1 small
    have hr : Arch.x86.cArgs[j]? = some Arch.x86.cArgs[j] := List.getElem?_eq_getElem hj
    rw [Sim.MachEv.argWord_reg hr]
    exact args j id _ v hid hr hv
  exact ⟨s0, g, fc, related, init, hfunc ▸ hfc, ⟨count, args', typed, ⟨[], by rw [← world]; exact .done _, by simpa using mailbox⟩⟩, rfl⟩

/-- `BootStart` on `f0LoweredAt L`, for any linkage `L`, from the same native side. -/
theorem bootStart_of_native_at (L : Frontend.Linkage)
    {er : BitVec 64} {lits : BeamcProofs.Sim.ConstArea}
    {outer : FirstHop isa reds model obj abiS (progS er lits) thunkOfS unpackS exportOfS}
    (native : BootNative er outer) :
    BootStart model obj abiS (progS er lits) certS (LinkAny.f0LoweredAt L) thunkOfS unpackS exportOfS
      outer := by
  intro call process booted_native booted point entered
  exact bootStart_of_native native call process booted_native booted point (f0_entry_at entered)

end Native

end BeamcProofs.Top.F0.BootEntry

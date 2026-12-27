import BeamcProofs.CertCheck.BootContract
import BeamcProofs.Sim.F0.TailDirect
import BeamcProofs.CertCheck.BootShape

/-!
# Boot: `boot_run`'s machine premises from `BootOk`

At the boot state `s0` of a certified function (`BootOk`), the src initial state's registers are
the arguments (`State.initial`), parameter `j` sits in register `arch.cArgs[j]`, and its word
represents argument `j` (`BootOk.argsRepr`). With the entry parameters distinct (`ParamsNodup`,
from `verify_function`), each parameter's slot is its index, so `boot_run`'s `hP` and `hw` hold for
the parameter words `paramW`.

Named premises: `nd` (`ParamsNodup`), `hal` (the checker ABI's `arg_locs` are the arch's argument
registers, `MachLoc.Reg`), `harg` (`ArgsInRegs`: every parameter has a register location).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.BootGlue

open BeamcCore.CertCheck
open BeamcProofs.Spec FullMachine
open BeamcProofs.CertCheck.BootCoh (IsParam)
open BeamcProofs.CertCheck.BootSrc (bootEs bootEs_val)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot)

theorem idxOf?_nodup {α : Type} [BEq α] [LawfulBEq α] {l : List α} (nd : l.Nodup) {j : Nat}
    {a : α} (h : l[j]? = some a) : l.idxOf? a = some j := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.idxOf?_eq_some_iff]
  refine ⟨hj, rfl, ?_⟩
  intro i hi e
  have := (List.Nodup.getElem_inj_iff nd).mp e
  omega

/-- The word of parameter `u`: the argument register of its index. -/
def paramW (entry : List BeamcCore.Opt.ssa.ValId) (cArgs : List Nat) (regs : Nat → BitVec 64)
    (u : Nat) : BitVec 64 :=
  match (entry.map (fun e : U32 => e.val)).idxOf? u with
  | some j => regs ((cArgs[j]?).getD 0)
  | none => 0

theorem paramW_at {entry : List BeamcCore.Opt.ssa.ValId} {cArgs : List Nat}
    {regs : Nat → BitVec 64} (nd : (entry.map (fun e : U32 => e.val)).Nodup) {j : Nat} {u : U32}
    {r : Nat} (hj : entry[j]? = some u) (hr : cArgs[j]? = some r) :
    paramW entry cArgs regs u.val = regs r := by
  have hm : (entry.map (fun e : U32 => e.val))[j]? = some u.val := by simp [hj]
  simp [paramW, idxOf?_nodup nd hm, hr]

theorem slot_at {entry : List BeamcCore.Opt.ssa.ValId}
    (nd : (entry.map (fun e : U32 => e.val)).Nodup) {j : Nat} {u : BeamcCore.Opt.ssa.ValId}
    (hj : entry[j]? = some u) : slot entry u = j := by
  have nd' : entry.Nodup := List.Nodup.of_map _ nd
  simp [slot, idxOf?_nodup nd' hj]

variable {W : Type}

/-- **`boot_run`'s `hw`**: a parameter in register `r` has the word `paramW`. -/
theorem boot_hw {entry : List BeamcCore.Opt.ssa.ValId} {cArgs : List Nat}
    {al : List BeamcCore.Opt.certfmt.MachLoc} {regs : Nat → BitVec 64}
    (nd : (entry.map (fun e : U32 => e.val)).Nodup)
    (hal : ∀ (j : Nat) (r : U32), al[j]? = some (BeamcCore.Opt.certfmt.MachLoc.Reg r) → cArgs[j]? = some r.val) :
    ∀ (u : U32) (j : Nat) (r : U32), entry[j]? = some u → al[j]? = some (BeamcCore.Opt.certfmt.MachLoc.Reg r) →
      regs r.val = paramW entry cArgs regs u.val :=
  fun _ _ _ hj hr => (paramW_at nd hj (hal _ _ hr)).symm

/-- **`boot_run`'s `hP`** from `BootOk`. -/
theorem boot_hP {arch : BeamcProofs.Sim.MachEv.Arch} {abi : BeamcProofs.Sim.MachEv.Abi}
    {prog : BeamcProofs.Sim.MachEv.Prog} {runtime : Runtime W} {s0 : BeamcProofs.Sim.MachEv.State W}
    {fc : BeamcProofs.Sim.MachRel.FuncCert} {process : Process W} {args : List FullVal}
    {al : List BeamcCore.Opt.certfmt.MachLoc} {lit : Nat → Option FullVal} {names : List String} {mark : Nat}
    (ok : BeamcProofs.Sim.F0.BootOk arch abi prog runtime s0 fc process args)
    (nd : (fc.entry.map (fun e : U32 => e.val)).Nodup)
    (hal : ∀ (j : Nat) (r : U32), al[j]? = some (BeamcCore.Opt.certfmt.MachLoc.Reg r) → arch.cArgs[j]? = some r.val)
    (harg : ∀ j : Nat, j < fc.entry.length → ∃ r : U32, al[j]? = some (BeamcCore.Opt.certfmt.MachLoc.Reg r)) :
    ∀ u, IsParam fc.entry u → ∃ t x, fc.fn.val_types.val[u]? = some t ∧
      (bootEs (fun n => args[n]?) fc.entry lit names mark).val u = some x ∧
      BeamcProofs.Sim.LaneRepr (BeamcProofs.Sim.MachEv.heapView arch prog s0) t
        (paramW fc.entry arch.cArgs s0.m.regs u) x := by
  rintro u ⟨j, u', hj, rfl⟩
  have hjl : j < fc.entry.length := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨r, hr⟩ := harg j hjl
  have hc := hal j r hr
  obtain ⟨v, hv⟩ : ∃ v, args[j]? = some v :=
    ⟨args[j]'(by rw [ok.count]; exact hjl), List.getElem?_eq_getElem _⟩
  obtain ⟨ty, hty, hrep⟩ := ok.argsRepr j u' v hj hv
  rw [BeamcProofs.Sim.MachEv.argWord_reg hc] at hrep
  refine ⟨ty, v, hty, ?_, ?_⟩
  · rw [bootEs_val u', slot_at nd hj]; exact hv
  · rw [paramW_at nd hj hc]; exact hrep

/-- **`boot_run`'s `hty`** from `BootOk`: an argument slot holds a parameter's value, which its
word represents in the parameter's lane; no other slot holds anything. -/
theorem boot_hty {arch : BeamcProofs.Sim.MachEv.Arch} {abi : BeamcProofs.Sim.MachEv.Abi}
    {prog : BeamcProofs.Sim.MachEv.Prog} {runtime : Runtime W} {s0 : BeamcProofs.Sim.MachEv.State W}
    {fc : BeamcProofs.Sim.MachRel.FuncCert} {process : Process W} {args : List FullVal}
    {al : List BeamcCore.Opt.certfmt.MachLoc}
    (ok : BeamcProofs.Sim.F0.BootOk arch abi prog runtime s0 fc process args)
    (hal : ∀ (j : Nat) (r : U32), al[j]? = some (BeamcCore.Opt.certfmt.MachLoc.Reg r) → arch.cArgs[j]? = some r.val)
    (harg : ∀ j : Nat, j < fc.entry.length → ∃ r : U32, al[j]? = some (BeamcCore.Opt.certfmt.MachLoc.Reg r)) :
    ∀ (v : BeamcCore.Opt.ssa.ValId) t x, fc.fn.val_types.val[v.val]? = some t →
      (fun n => args[n]?) (slot fc.entry v) = some x → BeamcProofs.SsaSym.LaneValue t x := by
  intro v t x ht hx
  simp only [slot] at hx
  split at hx
  · rename_i j hj
    obtain ⟨hjl, hjv, -⟩ := List.idxOf?_eq_some_iff.mp hj
    obtain ⟨r, hr⟩ := harg j hjl
    obtain ⟨ty, hty, hrep⟩ := ok.argsRepr j v x (by rw [List.getElem?_eq_getElem hjl, hjv]) hx
    have e : ty = t := Option.some.inj ((show fc.fn.val_types.val[v.val]? = some ty from hty).symm.trans ht)
    subst e
    exact BeamcProofs.CertCheck.BootShape.laneValue_of_laneRepr hrep
  · have : fc.entry.length + v.val ≥ args.length := by rw [ok.count]; omega
    rw [List.getElem?_eq_none this] at hx
    cases hx

end BeamcProofs.CertCheck.BootGlue

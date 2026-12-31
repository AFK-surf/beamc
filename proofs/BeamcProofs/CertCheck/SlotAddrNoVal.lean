import BeamcProofs.CertCheck.GcMachProd
import BeamcProofs.CertCheck.HomesSp

/-!
# `SLOT-ADDR-NOVAL` (P3 12-20)

`gcMach_of_site`'s premise `addrNoVal`: every address the collection carries reaches no value node.
A carried word is a root slot (`RootCarry`: `gc_boundary` accepted its address by `addr_tree`, a
stack-address tree, `AddrTree.addr_tree_sound`) or a CSR home (`CsrCarry`: an address of
`csr_homes`, a stack-address tree when `csr_homes` came from `csr_home_nodes`,
`HomesSp.csr_home_nodes_later`). So `addrNoVal_of_out` gives the premise from the collection's
`GcOut` and the homes' shape, with no assumption on the certificate's roots.
-/

namespace BeamcProofs.CertCheck.SlotAddrNoVal

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.ApplyGcSpec
open BeamcProofs.CertCheck.HomesSp (SpTerm spTerm_noVal)

/-- **`SLOT-ADDR-NOVAL`** at a collection: every carried address reaches no value node, given the
CSR homes are stack-address trees (`HomesSp.homesNoVal_of_later` / `csr_home_nodes_later`). -/
theorem addrNoVal_of_out {R : Reads} {lits : certcheck_word.Lits} {ar : Arena} {st : MState}
    {roots kept : Slice opt_verify.seg.Loc} {room : U32} {en : Bool} {saved : Slice opt_verify.seg.Loc}
    {ar1 ar2 arF : Arena} {st1 st2 stF : MState}
    (out : GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF)
    (homes : ∀ r a, (r, a) ∈ st1.csr_homes.val → SpTerm (wArena ar1) a.val) :
    ∀ e ∈ st2.mem.val, ∀ y w, Reaches (wArena ar1) e.1.val y →
      (wArena ar1)[y]? = some w → isValueNode w = false := by
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, rfl, -, -, -, -, hcar, -⟩ := out
  intro e he
  rcases hcar e he with ⟨⟨-, hsp⟩, -⟩ | ⟨-, -, ⟨r, hr, hne, -⟩, -⟩ | ⟨-, -, -, -, -, hnv, -⟩ | ⟨-, ⟨-, hsp⟩, -⟩
  · exact spTerm_noVal hsp
  · obtain ⟨r', hm⟩ := BeamcProofs.CertCheck.ApplyGc.csr_home_slot_mem hr hne
    exact spTerm_noVal (homes r' e.1 hm)
  · exact hnv
  · exact spTerm_noVal hsp

end BeamcProofs.CertCheck.SlotAddrNoVal

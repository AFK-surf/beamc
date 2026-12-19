import BeamcProofs.CertCheck.BootRun

/-!
# Boot: `CohAtE` at the entry cut (rule 12, `start_sound`, P3)

`boot_cohAtE_entry`: every entry preamble run (`EntryStart`, from `startRun_entry`) starts a
coherent target walk under the boot valuation, given the machine's boot facts as premises:

* `hP`: each entry parameter's word (`w u`, the word of its argument register, `hw`) represents
  its value (`BootOk.argsRepr`);
* `hcsr`: the entry CSRs are the machine's registers (`Ew.csr = entryCsr`);
* `hd`: the heap-top register's word;
* `hmemE`: the epoch-0 memory is the machine's;
* `hrg`: the regions lie in the machine's zones (V2's zones of `MachEv.Init`);
* `hterms`: every start term is a parameter's `Val` node (R3's start-terms change, extraction
  12-16 04:00; until then a named premise).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.BootCoh

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.BootStart
open BeamcProofs.CertCheck.BootEntry
open BeamcProofs.CertCheck.BootRun
open BeamcProofs.CertCheck.Live (Reaches Kid StateNode)
open BeamcProofs.CertCheck.LiveStep (ReachL)
open BeamcProofs.CertCheck.LiveWalk (Cov StateNodeF)

theorem wA {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {x : Nat} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (h : ar.nodes.val[x]? = some n) : (wArena ar)[x]? = some (ofExtractedLeaf n) := by
  simp [wArena, h]

theorem lt_of_get {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {x : Nat}
    {n : BeamcCore.Opt.ssa_sym.sym.Node} (h : ar.nodes.val[x]? = some n) :
    x < ar.nodes.val.length := (List.getElem?_eq_some_iff.mp h).1

/-- A childless non-value node reaches no value node. -/
theorem reachL_leaf {A : WArena} {x : Nat} {w : WNode} (hx : A[x]? = some w)
    (nv : isValueNode w = false) (nk : BeamcProofs.CertCheck.EvalStable.kidsW w = []) :
    ReachL (fun _ => False) A x := by
  intro y hy hv
  rcases Relation.ReflTransGen.cases_head hy with e | ⟨c, ⟨w', hw', -, k, hk, -⟩, -⟩
  · subst e; rw [hx] at hv; simp [nv] at hv
  · rw [hx] at hw'; cases hw'; rw [nk] at hk; cases hk

/-- A `Csr` node's boot word. -/
theorem ρb_csr {A : WArena} (wf : Arena.WF A) {E : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} {w : Nat → BitVec 64} {d : BitVec 64} {flv : Nat → FlagState} {i : Nat}
    {k : U8} (hi : A[i]? = some (.Csr k)) : ρb A E ρ φ w d flv i = (E.csr k.val).getD 0 := by
  rw [ρb, ρx_new wf (Nat.zero_le i), hi]
  rfl

/-- The entry parameters. -/
def IsParam (ps : List U32) (u : Nat) : Prop := ∃ (j : Nat) (u' : U32), ps[j]? = some u' ∧ u'.val = u

/-- **`CohAtE` at the entry cut.** -/
theorem boot_cohAtE_entry {Zn : BeamcProofs.CertCheck.Region.Zones}
    {ps : List U32} {al : List certfmt.MachLoc} {hr : U32}
    {ar0 ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {lits : certcheck_word.Lits} {R : Reads} {E : WEnv} {ρ : Nat → BitVec 64}
    {φ : Nat → FlagState} {w : Nat → BitVec 64} {d : BitVec 64} {flv : Nat → FlagState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    (es : EntryStart ps al hr ar0 ar st lits)
    (fa : BeamcProofs.CertCheck.Walk.Facts ar) (opq : OpqFree E)
    (hvn : E.valNode = bootValNode (wArena ar) vn)
    (hP : ∀ u, IsParam ps u → ∃ t x, vn u = some (t, x) ∧ BeamcProofs.Sim.LaneRepr E.view t (w u) x)
    (hw : ∀ (u : U32) (j : Nat) (r : U32), ps[j]? = some u → al[j]? = some (.Reg r) →
      R.reg r.val = w u.val)
    (hcsr : ∀ k : Nat, k < 256 → E.csr k = some (R.reg k))
    (hd : R.reg hr.val = d)
    (hmemE : E.memAt 0 = some R.mem)
    (hrg : BeamcProofs.CertCheck.Region.RegionFacts Zn
      (Eb (wArena ar) E ρ φ w d flv (bootLive (wArena ar) (IsParam ps)))
      (ρb (wArena ar) E ρ φ w d flv) st)
    (hterms : ∀ t ∈ st.terms.val, ∃ u, ar.nodes.val[t.val]? = some (.Val u) ∧ IsParam ps u.val) :
    BeamcProofs.CertCheck.CutWalk.CohAtE Zn R lits (ar, st)
      (Eb (wArena ar) E ρ φ w d flv (bootLive (wArena ar) (IsParam ps)))
      (ρb (wArena ar) E ρ φ w d flv) (φb (wArena ar) E ρ φ w d flv) := by
  have fa' := fa
  obtain ⟨wf, fu, no, sm⟩ := fa'
  have regs := es.regs no
  -- every register's node is in the arena
  have regLt : ∀ r x, RegHolds st r x → x < ar.nodes.val.length := by
    intro r x hx
    rcases regs r x hx with (⟨u, j, r', -, -, -, h⟩ | ⟨k, -, h⟩) | ⟨-, k, h⟩ <;> exact lt_of_get h
  refine boot_cohAtE fa opq ⟨es.sorted, regLt, Or.inl es.flags, es.nopin⟩
    (fun e he => by rw [es.mem] at he; cases he)
    ⟨fun hroom => by rw [es.room] at hroom; simp at hroom,
     fun t ht => by obtain ⟨u, hu, -⟩ := hterms t ht; exact lt_of_get hu⟩
    es.lits es.flags (boot_hv hvn hP) ?_ ?_ (fun x hx => by rw [es.mem] at hx; cases hx) hrg ?_
    es.memFacts es.mem
  · -- registers
    intro r x hx
    rcases regs r x hx with (⟨u, j, r', hj, hal, hr', h⟩ | ⟨k, hk, h⟩) | ⟨hrr, k, h⟩
    · rw [ρb_val wf (wA h), ← hr', hw u j r' hj hal]
    · rw [ρb_csr wf (wA h), hcsr k.val (by scalar_tac), ← hk]; rfl
    · rw [ρb_fresh wf (wA h), hrr, hd]
  · -- memory: no writes at epoch 0
    refine ⟨R.mem, ?_, ?_⟩
    · rw [es.epoch]; exact hmemE
    · rw [es.mem]; rfl
  · -- cover
    apply boot_cov
    intro x hx
    have hsn : StateNode st x := by
      rcases hx with hx | ⟨hf, -⟩
      · exact hx
      · exact absurd es.flags hf
    have ofReg : ∀ r, RegHolds st r x → x < ar.nodes.val.length ∧
        ((∃ v, (wArena ar)[x]? = some (.Val v) ∧ IsParam ps v.val) ∨
          ReachL (fun _ => False) (wArena ar) x) := by
      intro r hreg
      refine ⟨regLt r x hreg, ?_⟩
      rcases regs r x hreg with (⟨u, j, r', hj, -, -, h⟩ | ⟨k, -, h⟩) | ⟨-, k, h⟩
      · exact Or.inl ⟨u, wA h, j, u, hj, rfl⟩
      · exact Or.inr (reachL_leaf (wA h) rfl rfl)
      · exact Or.inr (reachL_leaf (wA h) rfl rfl)
    rcases hsn with ⟨e, he, hx⟩ | ⟨e, he, -⟩ | ⟨e, he, -⟩ | ⟨e, he, hx⟩ | ⟨t, ht, hx⟩
    · exact ofReg e.1.val ⟨e, he, rfl, hx⟩
    · rw [es.mem] at he; cases he
    · rw [es.tags] at he; cases he
    · rw [es.eregs] at he; exact ofReg e.1.val ⟨e, he, rfl, hx⟩
    · obtain ⟨u, hu, hp⟩ := hterms t ht
      subst hx
      exact ⟨lt_of_get hu, Or.inl ⟨u, wA hu, hp⟩⟩

end BeamcProofs.CertCheck.BootCoh

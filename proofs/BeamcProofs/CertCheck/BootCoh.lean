import BeamcProofs.CertCheck.BootRun
import BeamcProofs.CertCheck.Collect

/-!
# Boot: `CohAtE` at the entry cut (rule 12, `start_sound`, P3)

`boot_cohAtE_entry`: every entry preamble run (`EntryStart`, from `startRun_entry`) starts a
coherent target walk under the boot valuation, given the machine's boot facts as premises:

* `hP`: each entry parameter's word (`w u`, the word of its argument register, `hw`) represents
  its value (`BootOk.argsRepr`);
* `hcsr`: the entry CSRs are the machine's registers (`Ew.csr = entryCsr`);
* `hd`: the heap-top register's word;
* `hwc`: a parameter at `CtxWord off` has its word at `[ctx + off]` (`start_loc`'s start fact);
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

/-- Writing back the words memory already holds leaves it unchanged. -/
theorem applyWrites_self (ρ : Nat → BitVec 64) :
    ∀ (ws : List (U32 × U8 × U32)) (M : BeamcProofs.Sim.Memory),
      (∀ x ∈ ws, M.read64 (ρ x.1.val) = ρ x.2.2.val) → applyWrites ρ M ws = M
  | [], _, _ => rfl
  | x :: ws, M, h => by
    show applyWrites ρ (M.write64 (ρ x.1.val) (ρ x.2.2.val)) ws = M
    rw [← h x (by simp), BeamcProofs.CertCheck.Collect.write64_read64_self]
    exact applyWrites_self ρ ws M (fun y hy => h y (by simp [hy]))

/-- **`CohAtE` at the entry cut.** -/
theorem boot_cohAtE_entry {Zn : BeamcProofs.CertCheck.Region.Zones}
    {ps : List U32} {al : List BeamcCore.Opt.certfmt.MachLoc} {hr : U32}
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
    (hwc : ∀ (u : U32) (j : Nat) (off : U32), ps[j]? = some u → al[j]? = some (.CtxWord off) →
      R.mem.read64 (E.ctx + BitVec.ofNat 64 off.val) = w u.val)
    (hcsr : ∀ k : Nat, k < 256 → E.csr k = some (R.reg k))
    (hd : R.reg hr.val = d)
    (hmemE : E.memAt 0 = some R.mem)
    (hviewE : E.view = E.memAt.view 0)
    (hrg : BeamcProofs.CertCheck.Region.RegionFacts Zn
      (Eb (wArena ar) E ρ φ w d flv (bootLive (wArena ar) (IsParam ps)))
      (ρb (wArena ar) E ρ φ w d flv) st)
    (hterms : ∀ t ∈ st.terms.val, ∃ u, ar.nodes.val[t.val]? = some (.Val u) ∧ IsParam ps u.val)
    (memSpCtx : BeamcProofs.CertCheck.Coh.MemSpCtx Zn ar (ρb (wArena ar) E ρ φ w d flv) st.mem.val) :
    BeamcProofs.CertCheck.CutWalk.CohAtE Zn R lits (ar, st)
      (Eb (wArena ar) E ρ φ w d flv (bootLive (wArena ar) (IsParam ps)))
      (ρb (wArena ar) E ρ φ w d flv) (φb (wArena ar) E ρ φ w d flv) := by
  have fa' := fa
  obtain ⟨wf, fu, no, sm, -⟩ := fa'
  have regs := es.regs no
  -- the start facts: `[ctx + off]` holds the parameter's word (`hwc`)
  have pv := boot_pathVal wf fu opq ρ φ w d flv (bootLive (wArena ar) (IsParam ps)) (boot_hv hvn hP)
  have sv := BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal pv sm
  have memFact : ∀ e ∈ st.mem.val,
      R.mem.read64 (ρb (wArena ar) E ρ φ w d flv e.1.val) = ρb (wArena ar) E ρ φ w d flv e.2.2.val := by
    intro e he
    obtain ⟨-, j, u, off, c, hj, hal, hn, ha, -⟩ := es.mem e he
    obtain ⟨hv, hc⟩ := hn no
    rw [ha _ ar sv (List.prefix_refl _) no, pv.ctx c.val (wA hc), Eb_ctx, ρb_val wf (wA hv)]
    exact hwc u j off hj hal
  -- every register's node is in the arena
  have regLt : ∀ r x, RegHolds st r x → x < ar.nodes.val.length := by
    intro r x hx
    rcases regs r x hx with (⟨u, j, r', -, -, -, h⟩ | ⟨k, -, h⟩) | ⟨-, k, h⟩ <;> exact lt_of_get h
  refine boot_cohAtE fa opq ⟨es.sorted, regLt, Or.inl es.flags⟩
    (fun e he => by
      obtain ⟨-, j, u, off, c, hj, hal, hn, -, hrc⟩ := es.mem e he
      exact ⟨(hrc ar (List.prefix_refl _) no).1, lt_of_get (hn no).1⟩)
    ⟨fun hroom => by rw [es.room] at hroom; simp at hroom,
     fun t ht => by obtain ⟨u, hu, -⟩ := hterms t ht; exact lt_of_get hu,
     fun b hb => by rw [es.ctx_slots] at hb; cases hb⟩
    es.lits es.flags (boot_hv hvn hP) ?_ ?_ (fun x hx => (es.mem x hx).1) memSpCtx hrg ?_
    es.memFacts (fun M hM j hj _ => by
      have hM' : E.memAt 0 = some M := by rw [es.epoch] at hM; exact hM
      rw [hmemE] at hM'; cases hM'
      exact memFact _ (List.getElem_mem hj)) (by rw [es.epoch]; exact hviewE)
  · -- registers
    intro r x hx
    rcases regs r x hx with (⟨u, j, r', hj, hal, hr', h⟩ | ⟨k, hk, h⟩) | ⟨hrr, k, h⟩
    · rw [ρb_val wf (wA h), ← hr', hw u j r' hj hal]
    · rw [ρb_csr wf (wA h), hcsr k.val (by scalar_tac), ← hk]; rfl
    · rw [ρb_fresh wf (wA h), hrr, hd]
  · -- memory: the epoch-0 writes are the start facts, which memory already holds
    refine ⟨R.mem, ?_, ?_⟩
    · rw [es.epoch]; exact hmemE
    · exact (applyWrites_self _ _ _ memFact).symm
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
    rcases hsn with ⟨e, he, hx⟩ | ⟨e, he, hxm⟩ | ⟨e, he, -⟩ | ⟨e, he, hx⟩ | ⟨t, ht, hx⟩
    · exact ofReg e.1.val ⟨e, he, rfl, hx⟩
    · obtain ⟨-, j, u, off, c, hj, hal, hn, -, hrc⟩ := es.mem e he
      rcases hxm with rfl | rfl
      · exact ⟨(hrc ar (List.prefix_refl _) no).1, Or.inr (hrc ar (List.prefix_refl _) no).2⟩
      · obtain ⟨hv, -⟩ := hn no
        exact ⟨lt_of_get hv, Or.inl ⟨u, wA hv, j, u, hj, rfl⟩⟩
    · rw [es.tags] at he; cases he
    · rw [es.eregs] at he; exact ofReg e.1.val ⟨e, he, rfl, hx⟩
    · obtain ⟨u, hu, hp⟩ := hterms t ht
      subst hx
      exact ⟨lt_of_get hu, Or.inl ⟨u, wA hu, hp⟩⟩

end BeamcProofs.CertCheck.BootCoh

/- Replace self tail calls by entry edges, with an optional scheduling check. -/
import BeamcProofs.Opt.PassSound.Tail

namespace BeamcProofs.Opt.PassSound

open Spec
open Spec.Mach (ForwardSim Star ssaLTS)
open Sim.SsaToMach (ofInstr ofTerm instr_exec term_exec eval operands sourceExecute)

def tailArgs (f target : Nat) : Ssa.Term → Option (List Ssa.ValId)
  | .tailCallDirect g args => if f = target ∧ g = f then some args else none
  | _ => none

def tcoBlock (target : Nat) (charge : Bool) (f : Nat) (b : Ssa.Block) : Ssa.Block :=
  match tailArgs f target b.term with
  | none => b
  | some args => { b with instrs := b.instrs ++ if charge then [.redsCheck 1] else [],
                          term := .jump 0 args }

def tco (p : Ssa.Program) (f : Nat) (charge : Bool) : Ssa.Program :=
  { p with funcs := p.funcs.mapIdx fun i fn => ⟨fn.blocks.map (tcoBlock f charge i)⟩ }

theorem tco_blockOf (p : Ssa.Program) (f : Nat) (charge : Bool) (g b : Nat) :
    Ssa.blockOf (tco p f charge) g b = (Ssa.blockOf p g b).map (tcoBlock f charge g) := by
  simp only [tco, Ssa.blockOf, Array.getElem?_mapIdx]
  cases p.funcs[g]? <;> simp [Array.getElem?_map]

theorem tco_sameParams (p : Ssa.Program) (f : Nat) (charge : Bool) :
    SameParams p (tco p f charge) := by
  intro g b
  rw [tco_blockOf]
  cases Ssa.blockOf p g b with
  | none => rfl
  | some blk => cases ht : tailArgs g f blk.term <;> simp [tcoBlock, ht]

theorem tailArgs_some {func target t args} (h : tailArgs func target t = some args) :
    t = .tailCallDirect func args := by
  cases t <;> simp [tailArgs] at h
  case tailCallDirect callee as =>
    rw [h.1.2, h.2]


private theorem tco_instr {p q : Ssa.Program} (hp : SameParams p q) (he : p.primSem = q.primSem)
    {exact s t} (h : StateRefines AllValues exact s t) (i : Ssa.Instr) :
    ResultRefines AllValues exact (Ssa.stepInstr p s i) (Ssa.stepInstr q t i) := by
  rw [← instr_exec, ← instr_exec, ← he]
  by_cases heval : eval s.env (.run (ofInstr p.primSem i)) = .ok .stuck
  · rw [heval]
    exact .stuck _
  · rw [eval_refines h.env (fun _ _ => trivial) heval]
    exact execute_refines hp h _

private theorem tco_term {p q : Ssa.Program} (hp : SameParams p q)
    {exact s t} (h : StateRefines AllValues exact s t) (i : Ssa.Term) :
    ResultRefines AllValues exact (Ssa.stepTerm p s i) (Ssa.stepTerm q t i) := by
  rw [← term_exec, ← term_exec]
  by_cases heval : eval s.env (ofTerm i) = .ok .stuck
  · rw [heval]
    exact .stuck _
  · rw [eval_refines h.env (fun _ _ => trivial) heval]
    exact execute_refines hp h _

private def withBudget (n : Nat) : Ssa.StepRes → Ssa.StepRes
  | .next e s => .next e { s with reds := n }
  | r => r

private theorem ResultRefines.budget {r r' : Ssa.StepRes} {exact : Bool}
    (h : ResultRefines AllValues exact r r') (he : exact = false) (n : Nat) :
    ResultRefines AllValues exact r (withBudget n r') := by
  cases h with
  | next hobs hr => exact .next hobs ⟨by simp [hr.func_eq, hr.block_eq, hr.ip_eq], hr.env, hr.stack, by simp [he]⟩
  | stuck => exact .stuck _
  | done => exact .done _

/-- A replacement may need one preparatory silent step in the observation
that erases scheduler yields. -/
inductive TcoStep (q : Ssa.Program) (exact : Bool) (t : Ssa.State) :
    Ssa.StepRes → Prop where
  | direct {r} : ResultRefines AllValues exact r (Ssa.stepSsa q t) → TcoStep q exact t r
  | charged {r u} : (ssaObserved exact q).step t none u →
      ResultRefines AllValues exact r (Ssa.stepSsa q u) → TcoStep q exact t r

theorem tco_step {p f charge exact s t} (hc : charge = true → exact = false)
    (h : StateRefines AllValues exact s t) :
    TcoStep (tco p f charge) exact t (Ssa.stepSsa p s) := by
  let q := tco p f charge
  change TcoStep q exact t (Ssa.stepSsa p s)
  have hp : SameParams p q := tco_sameParams p f charge
  have hq : Ssa.blockOf q t.func t.block =
      (Ssa.blockOf p s.func s.block).map (tcoBlock f charge s.func) := by
    rw [h.func_eq, h.block_eq, tco_blockOf]
  cases hb : Ssa.blockOf p s.func s.block with
  | none =>
    apply TcoStep.direct
    rw [Ssa.stepSsa, hb]
    exact .stuck _
  | some b =>
    have hstart : Ssa.blockOf q t.func t.block = some (tcoBlock f charge s.func b) := by simp [hq, hb]
    cases hi : b.instrs[s.ip]? with
    | some i =>
      have hn := List.getElem?_eq_some_iff.mp hi
      obtain ⟨hlt, _⟩ := hn
      apply TcoStep.direct
      have ht : (tcoBlock f charge s.func b).instrs[t.ip]? = some i := by
        rw [h.ip_eq]
        unfold tcoBlock
        split
        · exact hi
        · simpa only [List.getElem?_append_left hlt] using hi
      simp only [Ssa.stepSsa, hb, hi, hstart, ht]
      exact tco_instr hp rfl h i
    | none =>
      by_cases hlen : s.ip = b.instrs.length
      · simp only [Ssa.stepSsa, hb, hi]
        simp only [hlen, ↓reduceIte]
        have htlen : t.ip = b.instrs.length := h.ip_eq.trans hlen
        cases ha : tailArgs s.func f b.term with
        | none =>
          apply TcoStep.direct
          have hb' : Ssa.blockOf q t.func t.block = some b := by simpa [tcoBlock, ha] using hstart
          simp only [Ssa.stepSsa, hb', h.ip_eq, hi]
          simp only [hlen, ↓reduceIte]
          exact tco_term hp h b.term
        | some args =>
          rw [tailArgs_some ha]
          cases hch : charge with
          | false =>
            apply TcoStep.direct
            simpa [Ssa.stepSsa, hstart, tcoBlock, ha, hch, h.ip_eq, hlen] using tail_jump hp h args
          | true =>
            let u := { t with ip := t.ip + 1, reds := if t.reds = 0 then 3999 else t.reds - 1 }
            have hex := hc hch
            have hu : (ssaObserved exact q).step t none u := by
              refine ⟨if t.reds = 0 then some .yield else none, ?_, by simp [observeEvent, hex]⟩
              have hread : (b.instrs ++ [.redsCheck 1])[t.ip]? = some (.redsCheck 1) := by
                rw [List.getElem?_append_right (by omega), htlen, Nat.sub_self]
                rfl
              simp only [Ssa.stepSsa, hstart, tcoBlock, ha, hch, ↓reduceIte, hread]
              exact inserted_check q t
            apply TcoStep.charged hu
            have hbu : Ssa.blockOf q u.func u.block = some (tcoBlock f charge s.func b) := hstart
            rw [Ssa.stepSsa, hbu]
            have hup : u.ip = (b.instrs ++ [Ssa.Instr.redsCheck 1]).length := by
              simp [u, htlen]
            have hr := tail_jump hp h args
            have hj : Ssa.stepTerm q u (.jump 0 args) =
                withBudget u.reds (Ssa.stepTerm q t (.jump 0 args)) := by
              simp only [Ssa.stepTerm, Ssa.gotoEdge, Ssa.enterBlock]
              cases hsv : Ssa.getVs t.env args with
              | none => rfl
              | some vs =>
                change Ssa.enterBlock q u 0 vs = withBudget u.reds (Ssa.enterBlock q t 0 vs)
                simp only [Ssa.enterBlock]
                change (match Ssa.blockOf q t.func 0 with
                  | none => Ssa.StepRes.stuck
                  | some blk =>
                    match Ssa.setVs t.env blk.params vs with
                    | none => Ssa.StepRes.stuck
                    | some env => Ssa.StepRes.next none {u with block := 0, ip := 0, env}) = _
                cases hh : Ssa.blockOf q t.func 0 with
                | none => rfl
                | some blk =>
                  simp only
                  cases Ssa.setVs t.env blk.params vs <;> rfl
            simp [tcoBlock, ha, hch, hup, hj]
            exact hr.budget hex _
      · simp only [Ssa.stepSsa, hb, hi, hlen, ↓reduceIte]
        exact .direct (.stuck _)

theorem tco_sim_observed {p f charge exact} (hc : charge = true → exact = false) :
    ForwardSim (ssaObserved exact p) (ssaObserved exact (tco p f charge))
      (StateRefines AllValues exact) := by
  constructor
  · rintro s t hr _ s' ⟨e, he, rfl⟩
    cases tco_step (f := f) hc hr with
    | direct hd =>
      obtain ⟨u, hu, hr'⟩ := hd.step he
      exact ⟨u, Star.single hu, hr'⟩
    | charged hc hd =>
      obtain ⟨u, hu, hr'⟩ := hd.step he
      exact ⟨u, Star.step (e := none) hc (Star.single hu), hr'⟩
  · intro s t o hr ho
    cases tco_step (f := f) hc hr with
    | direct hd => exact ⟨t, Star.refl _, hd.final ho⟩
    | charged hc hd => exact ⟨_, Star.single hc, hd.final ho⟩

theorem tco_sim (p : Ssa.Program) (f : Nat) :
    ForwardSim (ssaLTS p) (ssaLTS (tco p f false)) (StateRefines AllValues true) :=
  tco_sim_observed (p := p) (f := f) (charge := false) (exact := true) (by simp)

theorem tco_with_check_outcome_sim (p : Ssa.Program) (f : Nat) :
    ForwardSim (ssaObserved false p) (ssaObserved false (tco p f true)) (StateRefines AllValues false) :=
  tco_sim_observed (fun _ => rfl)

def entryChecks (p : Ssa.Program) (f : Nat) : Bool :=
  ((Ssa.blockOf p f 0).map fun b => b.instrs.any fun
    | .redsCheck c => c > 0
    | _ => false).getD false

def tcoWithScheduling (p : Ssa.Program) (f : Nat) : Ssa.Program :=
  tco p f (!entryChecks p f)

theorem tco_with_entry_check {p : Ssa.Program} {f : Nat}
    (h : entryChecks p f = true) :
    ForwardSim (ssaLTS p) (ssaLTS (tcoWithScheduling p f)) (StateRefines AllValues true) := by
  unfold tcoWithScheduling
  rw [h]
  exact tco_sim p f

theorem tco_without_entry_check {p : Ssa.Program} {f : Nat}
    (h : entryChecks p f = false) :
    ForwardSim (ssaObserved false p) (ssaObserved false (tcoWithScheduling p f))
      (StateRefines AllValues false) := by
  unfold tcoWithScheduling
  rw [h]
  exact tco_with_check_outcome_sim p f

end BeamcProofs.Opt.PassSound

/-
  Execution lemmas for the BEAM → CoreSSA simulation: environments (`getVs` / `setVs` /
  `setV` on the translation's value ids), single SSA steps, `Star` chaining, and block
  lookup in the translated program.
-/
import BeamcProofs.Sim.BeamToSsa.Defs

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS Obs)

/-! ## Value ids -/

theorem rid_inj {nx pc i j : Nat} : rid nx pc i = rid nx pc j ↔ i = j := by
  unfold rid; omega

theorem rid_ne_tmp {nx pc i k : Nat} (h : i < nx) : rid nx pc i ≠ tmp nx pc k := by
  unfold tmp rid; omega

theorem tmp_ne {nx pc k k' : Nat} (h : k ≠ k') : tmp nx pc k ≠ tmp nx pc k' := by
  unfold tmp rid; omega

theorem setV_same (env : Ssa.Env) (d : Nat) (v : Val) : Ssa.setV env d v d = some v := by
  simp [Ssa.setV]

theorem setV_ne (env : Ssa.Env) {d k : Nat} (v : Val) (h : k ≠ d) :
    Ssa.setV env d v k = env k := by
  simp [Ssa.setV, h]

theorem setV_rid_tmp (env : Ssa.Env) {nx pc i k : Nat} (v : Val) (h : i < nx) :
    Ssa.setV env (tmp nx pc k) v (rid nx pc i) = env (rid nx pc i) :=
  setV_ne env v (rid_ne_tmp h)

theorem setV_tmp_tmp (env : Ssa.Env) {nx pc k k' : Nat} (v : Val) (h : k' ≠ k) :
    Ssa.setV env (tmp nx pc k) v (tmp nx pc k') = env (tmp nx pc k') :=
  setV_ne env v (tmp_ne h)

/-! ## `getVs` / `setVs` -/

theorem getVs_map {α : Type} (env : Ssa.Env) (g : α → Nat) (f : α → Val) :
    ∀ l : List α, (∀ a ∈ l, env (g a) = some (f a)) → Ssa.getVs env (l.map g) = some (l.map f)
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons, Ssa.getVs, h a List.mem_cons_self,
      getVs_map env g f l (fun b hb => h b (List.mem_cons_of_mem a hb))]
    rfl

theorem getVs_append (env : Ssa.Env) (xs ys : List Nat) (vs ws : List Val)
    (h1 : Ssa.getVs env xs = some vs) (h2 : Ssa.getVs env ys = some ws) :
    Ssa.getVs env (xs ++ ys) = some (vs ++ ws) := by
  induction xs generalizing vs with
  | nil => simp only [Ssa.getVs] at h1; cases h1; simpa using h2
  | cons x xs ih =>
    simp only [Ssa.getVs] at h1
    cases hx : env x with
    | none => simp [hx] at h1
    | some v =>
      cases hxs : Ssa.getVs env xs with
      | none => simp [hx, hxs] at h1
      | some vs' =>
        simp [hx, hxs] at h1
        subst h1
        simp [Ssa.getVs, hx, ih vs' hxs]

theorem setVs_other (env env' : Ssa.Env) (k : Nat) :
    ∀ (ds : List Nat) (vs : List Val), Ssa.setVs env ds vs = some env' → k ∉ ds → env' k = env k
  | [], [], h, _ => by simp [Ssa.setVs] at h; rw [h]
  | [], _ :: _, h, _ => by simp [Ssa.setVs] at h
  | _ :: _, [], h, _ => by simp [Ssa.setVs] at h
  | d :: ds, v :: vs, h, hk => by
    simp only [Ssa.setVs] at h
    have hk' : k ∉ ds := fun hm => hk (List.mem_cons_of_mem d hm)
    rw [setVs_other _ env' k ds vs h hk']
    exact setV_ne env v (fun he => hk (he ▸ List.mem_cons_self))

theorem setVs_map {α : Type} (env : Ssa.Env) (g : α → Nat) (f : α → Val) :
    ∀ l : List α, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b) →
      ∃ env', Ssa.setVs env (l.map g) (l.map f) = some env' ∧
        ∀ a ∈ l, env' (g a) = some (f a)
  | [], _, _ => ⟨env, rfl, by simp⟩
  | a :: l, hnd, hinj => by
    have hnd' := (List.nodup_cons.mp hnd)
    obtain ⟨env', h1, h2⟩ := setVs_map (Ssa.setV env (g a) (f a)) g f l hnd'.2
      (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
    refine ⟨env', by simpa [Ssa.setVs] using h1, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · have hnot : g b ∉ l.map g := by
        intro hm
        obtain ⟨c, hc, hgc⟩ := List.mem_map.mp hm
        have := hinj c (List.mem_cons_of_mem b hc) b List.mem_cons_self hgc
        exact hnd'.1 (this ▸ hc)
      rw [setVs_other _ env' (g b) _ _ h1 hnot]
      exact setV_same env (g b) (f b)
    · exact h2 b hb

/-- Entering a block of `pc` with the register values `f`. -/
theorem setVs_regs (env : Ssa.Env) (nx pc : Nat) (f : Nat → Val) :
    ∃ env', Ssa.setVs env (regs nx pc) ((List.range nx).map f) = some env' ∧
      ∀ i < nx, env' (rid nx pc i) = some (f i) := by
  obtain ⟨env', h1, h2⟩ := setVs_map env (rid nx pc) f (List.range nx) List.nodup_range
    (fun a _ b _ h => rid_inj.mp h)
  exact ⟨env', h1, fun i hi => h2 i (List.mem_range.mpr hi)⟩

theorem getVs_regs (env : Ssa.Env) (nx pc : Nat) (f : Nat → Val)
    (h : ∀ i < nx, env (rid nx pc i) = some (f i)) :
    Ssa.getVs env (regs nx pc) = some ((List.range nx).map f) :=
  getVs_map env (rid nx pc) f _ (fun i hi => h i (List.mem_range.mp hi))

/-! ## Steps and `Star` -/

theorem step_instr {p : Ssa.Program} {q : Ssa.State} {blk : Ssa.Block} {ins : Ssa.Instr}
    (hb : Ssa.blockOf p q.func q.block = some blk) (hi : blk.instrs[q.ip]? = some ins) :
    Ssa.stepSsa p q = Ssa.stepInstr p q ins := by
  unfold Ssa.stepSsa; rw [hb]; simp only [hi]

theorem step_term {p : Ssa.Program} {q : Ssa.State} {blk : Ssa.Block}
    (hb : Ssa.blockOf p q.func q.block = some blk) (hi : q.ip = blk.instrs.length) :
    Ssa.stepSsa p q = Ssa.stepTerm p q blk.term := by
  unfold Ssa.stepSsa; rw [hb]
  have : blk.instrs[q.ip]? = none := by simp [hi]
  simp only [this]; simp [hi]

/-- Observable trace of one SSA step. -/
abbrev obs (ev : Option Ssa.Event) : List Obs := (ev.map fun _ => Obs.yield).toList

theorem star1 {p : Ssa.Program} {q q' : Ssa.State} {ev : Option Ssa.Event}
    (h : Ssa.stepSsa p q = .next ev q') : Star (ssaLTS p) q (obs ev) q' :=
  Star.single ⟨ev, h, rfl⟩

/-- A silent step in front of a run. -/
theorem star_cons {p : Ssa.Program} {q q' q'' : Ssa.State} {tr : List Obs}
    (h : Ssa.stepSsa p q = .next none q') (h' : Star (ssaLTS p) q' tr q'') :
    Star (ssaLTS p) q tr q'' := by
  have := Star.trans (star1 h) h'
  simpa [obs] using this

/-- A step with event `ev` in front of a silent run. -/
theorem star_ev {p : Ssa.Program} {q q' q'' : Ssa.State} {ev : Option Ssa.Event}
    (h : Ssa.stepSsa p q = .next ev q') (h' : Star (ssaLTS p) q' [] q'') :
    Star (ssaLTS p) q (obs ev) q'' := by
  simpa using Star.trans (star1 h) h'

/-! ## Block lookup in the translated program -/

theorem blockOf_body (nx : Nat) (code : Beam.Code) {i : Nat} (h : i < nBlocks code) :
    Ssa.blockOf (prog nx code) 1 i = some (blockAt nx code i) := by
  simp [Ssa.blockOf, prog, bodyFunc, h]

theorem blockOf_root (nx : Nat) (code : Beam.Code) :
    Ssa.blockOf (prog nx code) 0 0 = some (rootBlk nx) := by
  simp [Ssa.blockOf, prog, rootFunc]

theorem blockAt_main (nx : Nat) (code : Beam.Code) (pc : Nat) :
    blockAt nx code (mainIdx pc) = mainBlk nx code pc := by
  unfold blockAt mainIdx
  simp only [show (3 * pc + 1 = 0) = False from by simp, show ((3 * pc + 1 - 1) % 3 = 0) = True from by simp, ite_false, ite_true]
  congr 1; omega

theorem blockAt_aux1 (nx : Nat) (code : Beam.Code) (pc : Nat) :
    blockAt nx code (aux1Idx pc) = aux1Blk nx code pc := by
  unfold blockAt aux1Idx
  simp only [show (3 * pc + 2 = 0) = False from by simp, show ((3 * pc + 2 - 1) % 3 = 0) = False from by simp, show ((3 * pc + 2 - 1) % 3 = 1) = True from by simp, ite_false, ite_true]
  congr 1; omega

theorem blockAt_aux2 (nx : Nat) (code : Beam.Code) (pc : Nat) :
    blockAt nx code (aux2Idx pc) = aux2Blk nx code pc := by
  unfold blockAt aux2Idx
  simp only [show (3 * pc + 3 = 0) = False from by simp, show ((3 * pc + 3 - 1) % 3 = 0) = False from by simp, show ((3 * pc + 3 - 1) % 3 = 1) = False from by simp, ite_false]
  congr 1; omega

theorem blockOf_main (nx : Nat) (code : Beam.Code) {pc : Nat} (h : pc ≤ code.size) :
    Ssa.blockOf (prog nx code) 1 (mainIdx pc) = some (mainBlk nx code pc) := by
  rw [blockOf_body nx code (by unfold mainIdx nBlocks; omega), blockAt_main]

theorem blockOf_aux1 (nx : Nat) (code : Beam.Code) {pc : Nat} (h : pc ≤ code.size) :
    Ssa.blockOf (prog nx code) 1 (aux1Idx pc) = some (aux1Blk nx code pc) := by
  rw [blockOf_body nx code (by unfold aux1Idx nBlocks; omega), blockAt_aux1]

theorem blockOf_aux2 (nx : Nat) (code : Beam.Code) {pc : Nat} (h : pc ≤ code.size) :
    Ssa.blockOf (prog nx code) 1 (aux2Idx pc) = some (aux2Blk nx code pc) := by
  rw [blockOf_body nx code (by unfold aux2Idx nBlocks; omega), blockAt_aux2]

theorem blockOf_dispatch (nx : Nat) (code : Beam.Code) :
    Ssa.blockOf (prog nx code) 1 0 = some (dispatchBlk nx code) := by
  rw [blockOf_body nx code (by unfold nBlocks; omega)]; rfl

theorem findLabel_lt {code : Beam.Code} {l t : Nat} (h : Beam.findLabel code l = some t) :
    t < code.size := by
  unfold Beam.findLabel at h
  obtain ⟨ht, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp h
  exact ht

theorem pc_lt_of_get {code : Beam.Code} {pc : Nat} {ins : Beam.Instr}
    (h : code[pc]? = some ins) : pc < code.size := by
  rcases Nat.lt_or_ge pc code.size with hl | hl
  · exact hl
  · simp [Array.getElem?_eq_none hl] at h

end BeamcProofs.Sim.BeamToSsa

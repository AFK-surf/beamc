/-
  Execution lemmas for the BEAM → CoreSSA simulation: value ids, environments
  (`getVs` / `setVs` / `setV`), single SSA steps, `Star` chaining, block lookup.
-/
import BeamcProofs.Sim.BeamToSsa.Enc

namespace BeamcProofs.Sim.BeamToSsa

open BeamcProofs.Spec
open BeamcProofs.Spec.Mach (Star ssaLTS Obs)

/-! ## Value ids -/

theorem rid_inj {p i j : Nat} : rid p i = rid p j ↔ i = j := by
  simp [rid, Nat.pair_eq_pair]

/-- Discharge `id ≠ id'` between ids of one pc. -/
macro "ids" : tactic =>
  `(tactic| (simp only [tmp, fid, retId, eltId, rid, Nat.pair_eq_pair, ne_eq, not_and, true_and,
    and_true, forall_const]; omega))

theorem setV_same (env : Ssa.Env) (d : Nat) (v : Val) : Ssa.setV env d v d = some v := by
  simp [Ssa.setV]

theorem setV_ne (env : Ssa.Env) {d k : Nat} (v : Val) (h : k ≠ d) :
    Ssa.setV env d v k = env k := by
  simp [Ssa.setV, h]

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

theorem getVs_cons (env : Ssa.Env) (x : Nat) (xs : List Nat) (v : Val) (vs : List Val)
    (h1 : env x = some v) (h2 : Ssa.getVs env xs = some vs) :
    Ssa.getVs env (x :: xs) = some (v :: vs) := by
  simp [Ssa.getVs, h1, h2]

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

theorem setVs_append (env : Ssa.Env) :
    ∀ (xs : List Nat) (vs : List Val) (ys : List Nat) (ws : List Val), xs.length = vs.length →
      Ssa.setVs env (xs ++ ys) (vs ++ ws) = (Ssa.setVs env xs vs).bind (fun e => Ssa.setVs e ys ws)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, v :: vs, ys, ws, h => by
    simp only [List.cons_append, Ssa.setVs]
    exact setVs_append _ xs vs ys ws (by simpa using h)

/-- The values of a state vector. -/
def svVals (nx : Nat) (f : Nat → Val) (F : Val) : List Val := (List.range nx).map f ++ [F]

/-- Reading a state vector whose registers hold `f` and frame value `F`. -/
theorem getVs_sv (env : Ssa.Env) (nx : Nat) (sv : SV) (f : Nat → Val) (F : Val)
    (hr : ∀ i < nx, env (sv.r i) = some (f i)) (hf : env sv.f = some F) :
    Ssa.getVs env (sv.args nx) = some (svVals nx f F) :=
  getVs_append _ _ _ _ _ (getVs_map env sv.r f _ (fun i hi => hr i (List.mem_range.mp hi)))
    (by simp [Ssa.getVs, hf])

/-- Binding the parameters of the main block of `pc`. -/
theorem setVs_sv (env : Ssa.Env) (nx pc : Nat) (f : Nat → Val) (F : Val) :
    ∃ env', Ssa.setVs env ((svOf nx pc).args nx) (svVals nx f F) = some env' ∧
      (∀ i < nx, env' (rid pc i) = some (f i)) ∧ env' (fid nx pc) = some F := by
  obtain ⟨envA, h1, h2⟩ := setVs_map env (rid pc) f (List.range nx) List.nodup_range
    (fun a _ b _ h => rid_inj.mp h)
  refine ⟨Ssa.setV envA (fid nx pc) F, ?_, fun i hi => ?_, setV_same _ _ _⟩
  · simp only [SV.args, svOf, svVals]
    rw [setVs_append _ _ _ _ _ (by simp), h1]
    rfl
  · rw [setV_ne _ _ (by simp [fid, rid_inj]; omega)]
    exact h2 i (List.mem_range.mpr hi)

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

abbrev obs (ev : Option Ssa.Event) : List Obs := (ev.map fun _ => Obs.yield).toList

theorem star1 {p : Ssa.Program} {q q' : Ssa.State} {ev : Option Ssa.Event}
    (h : Ssa.stepSsa p q = .next ev q') : Star (ssaLTS p) q (obs ev) q' :=
  Star.single ⟨ev, h, rfl⟩

theorem star_cons {p : Ssa.Program} {q q' q'' : Ssa.State} {tr : List Obs}
    (h : Ssa.stepSsa p q = .next none q') (h' : Star (ssaLTS p) q' tr q'') :
    Star (ssaLTS p) q tr q'' := by
  have := Star.trans (star1 h) h'
  simpa [obs] using this

theorem star_ev {p : Ssa.Program} {q q' q'' : Ssa.State} {ev : Option Ssa.Event}
    (h : Ssa.stepSsa p q = .next ev q') (h' : Star (ssaLTS p) q' [] q'') :
    Star (ssaLTS p) q (obs ev) q'' := by
  simpa using Star.trans (star1 h) h'

theorem star_pre {p : Ssa.Program} {q q1 q2 : Ssa.State} {tr : List Obs}
    (h1 : Star (ssaLTS p) q [] q1) (h2 : Star (ssaLTS p) q1 tr q2) : Star (ssaLTS p) q tr q2 := by
  simpa using Star.trans h1 h2

/-! ## Block lookup -/

theorem blockOf_body (nx : Nat) (code : Beam.Code) {i : Nat} (h : i < nBlocks code) :
    Ssa.blockOf (prog nx code) 1 i = some (blockAt nx code i) := by
  simp [Ssa.blockOf, prog, bodyFunc, h]

theorem blockOf_main (nx : Nat) (code : Beam.Code) {pc : Nat} (h : pc ≤ code.size) :
    Ssa.blockOf (prog nx code) 1 (mainIdx pc) = some (mainBlk nx code pc) := by
  rw [blockOf_body nx code (by unfold mainIdx nBlocks; omega)]
  unfold blockAt mainIdx
  rw [if_neg (by omega), if_pos (by omega)]
  congr 2; omega

theorem blockOf_aux (nx : Nat) (code : Beam.Code) {pc j : Nat} (h : pc ≤ code.size) (hj : j < 8) :
    Ssa.blockOf (prog nx code) 1 (auxIdx pc j) = some (auxBlk nx code pc j) := by
  rw [blockOf_body nx code (by unfold auxIdx nBlocks; omega)]
  unfold blockAt auxIdx entryPc
  have h1 : (9 * pc + 2 + j - 1) / 9 = pc := by omega
  have h2 : (9 * pc + 2 + j - 1) % 9 - 1 = j := by omega
  rw [if_neg (by omega), if_neg (by omega), h1, if_neg (by omega), h2]

theorem blockOf_entry (nx : Nat) (code : Beam.Code) :
    Ssa.blockOf (prog nx code) 1 0 = some (entryBlk nx code) := by
  rw [blockOf_body nx code (by unfold nBlocks; omega)]; rfl

theorem blockOf_entryAux (nx : Nat) (code : Beam.Code) {j : Nat} (hj : j < 8) :
    Ssa.blockOf (prog nx code) 1 (auxIdx (entryPc code) j) = some (entryAux nx code j) := by
  rw [blockOf_body nx code (by unfold auxIdx nBlocks entryPc; omega)]
  unfold blockAt auxIdx
  have h2 : (9 * entryPc code + 2 + j - 1) % 9 - 1 = j := by omega
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), h2]

theorem blockOf_root (nx : Nat) (code : Beam.Code) (b : Nat) :
    Ssa.blockOf (prog nx code) 0 b = (rootFunc nx).blocks[b]? := by
  simp [Ssa.blockOf, prog]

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

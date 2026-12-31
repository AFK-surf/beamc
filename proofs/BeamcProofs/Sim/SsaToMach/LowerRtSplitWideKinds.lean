/-
L1 part 2: the one-result chains of `split_wide_ops` (`split_map_put`, `split_update_record`)
satisfy `Chain.Contract`.

Chunk `j` reads the previous chunk's result (the wide row's first operand for `j = 0`) and its
own operands, and writes a fresh temporary (the wide row's destination for the last chunk). Every
chunk can fail, so `w` is the last row. The wide row evaluates to the chunks chained with
`chain1` (`Chain1.Sem`, discharged per primitive by `putMap_chunks` / `updateRecord_chunks`).
-/
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideChain

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Kinds

open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Sim.SsaToMach.StackMapCheck.LiveStep (Agree)
open Chain

variable {World : Type}

/-- A one-result chain: chunk `j` is `op j` on `cur j :: args j`, writing `out j`. -/
structure Chain1 where
  head : Operand
  chunks : List (Prim × List Operand)
  temps : List Nat
  dst : Nat
  fb : Option Nat

namespace Chain1

variable (c : Chain1)

def k : Nat := c.chunks.length
def op (j : Nat) : Prim := (c.chunks.getD j (.gcSafepoint 0, [])).1
def args (j : Nat) : List Operand := (c.chunks.getD j (.gcSafepoint 0, [])).2
def cur (j : Nat) : Operand := if j = 0 then c.head else .param (c.temps.getD (j - 1) 0 + 1)
def out (j : Nat) : Nat := if j + 1 = c.k then c.dst else c.temps.getD j 0
def row (j : Nat) : PrimBlock := ⟨c.op j, c.cur j :: c.args j, [c.out j], c.fb⟩
def rows : List PrimBlock := (List.range c.k).map c.row
def wide (wop : Prim) : PrimBlock := ⟨wop, c.head :: (c.chunks.map (·.2)).flatten, [c.dst], c.fb⟩

/-- Well-formed chain: distinct fresh temporaries that no operand reads and that differ from the
destination. -/
structure WF : Prop where
  pos : 0 < c.k
  temps_len : c.temps.length = c.k - 1
  nodup : c.temps.Nodup
  dst_fresh : c.dst ∉ c.temps
  reads_fresh : ∀ o ∈ c.head :: (c.chunks.map (·.2)).flatten, ∀ s, o = .param (s + 1) → s ∉ c.temps

/-- The chunks chained: `acc j` is the outcome of chunks `0..j` on head value `mv` and chunk
operand values `vals`. -/
def acc (runtime : Runtime World) (m : Nat) (process : Process World) (mv : FullVal)
    (vals : Nat → List FullVal) : Nat → PrimOutcome World
  | 0 => Prim.eval runtime m process (c.op 0) (mv :: vals 0)
  | j + 1 => chain1 (acc runtime m process mv vals j)
      fun v => Prim.eval runtime m process (c.op (j + 1)) (v :: vals (j + 1))

/-- What the chunks and the wide row compute. -/
structure Sem (runtime : Runtime World) (m : Nat) (wop : Prim) : Prop where
  /-- A successful chunk returns one value and leaves the process and the trace alone. -/
  pure : ∀ j < c.k, ∀ process vs vs' process' tr,
    Prim.eval runtime m process (c.op j) vs = .values vs' process' tr →
      ∃ v, vs' = [v] ∧ process' = process ∧ tr = []
  widePure : ∀ process vs vs' process' tr,
    Prim.eval runtime m process wop vs = .values vs' process' tr →
      ∃ v, vs' = [v] ∧ process' = process ∧ tr = []
  /-- The wide row is the chain of the chunks. -/
  chained : ∀ process mv (vals : Nat → List FullVal), (∀ j < c.k, (vals j).length = (c.args j).length) →
    Prim.eval runtime m process wop (mv :: ((List.range c.k).map vals).flatten) =
      c.acc runtime m process mv vals (c.k - 1)


/-! ### Rows on register files -/

/-- A row's result once its operands are read: `primStep` after the evaluation. -/
def toRow (o : PrimOutcome World) (regs : RegFile) (d : Nat) : RowResult World :=
  match o with
  | .malformed => .stuck
  | .values defs p tr =>
    match bindResults regs [d] defs with
    | some regs' => .ok regs' p tr
    | none => .stuck
  | .failed e p tr => .fail e p tr


theorem mapM_congr' {α β : Type _} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.mapM_cons, h a List.mem_cons_self, mapM_congr' fun b hb => h b (List.mem_cons_of_mem a hb)]

theorem primStep_of_reads (runtime : Runtime World) (m : Nat) {b : PrimBlock} {regs : RegFile}
    {process : Process World} {vs : List FullVal} {d : Nat} (hd : b.replacements = [d])
    (reads : b.args.mapM (Operand.read regs) = some vs) :
    primStep runtime m b regs process = toRow (Prim.eval runtime m process b.op vs) regs d := by
  unfold primStep toRow
  rw [reads, hd]
  rfl

theorem rows_length : c.rows.length = c.k := by simp [rows]

theorem rows_getElem {i : Nat} (h : i < c.rows.length) : c.rows[i] = c.row i := by
  simp [rows]

/-- Past the first outcome that is not one value, the chain keeps it. -/
theorem acc_stays (runtime : Runtime World) (m : Nat) (process : Process World) (mv : FullVal)
    (vals : Nat → List FullVal) {i : Nat} (notOne : ∀ v p tr, c.acc runtime m process mv vals i ≠ .values [v] p tr) :
    ∀ d, c.acc runtime m process mv vals (i + d) = c.acc runtime m process mv vals i
  | 0 => rfl
  | d + 1 => by
    have ih := acc_stays runtime m process mv vals notOne d
    show chain1 (c.acc runtime m process mv vals (i + d)) _ = _
    rw [ih]
    unfold chain1
    split
    · rename_i v p tr h; exact absurd h (notOne v p tr)
    · rfl


theorem chunks_args : c.chunks.map (·.2) = (List.range c.k).map c.args := by
  apply List.ext_getElem
  · simp [k]
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range, args]
    rw [List.getD_eq_getElem _ _ (by simpa [k] using h2)]

theorem mapM_flatten_map {f : Operand → Option FullVal} :
    ∀ (n : Nat) (g : Nat → List Operand) (start : Nat) (ys : List FullVal),
      (((List.range' start n).map g).flatten).mapM f = some ys →
      ∀ j, start ≤ j → j < start + n → ∃ vs, (g j).mapM f = some vs
  | 0, _, _, _, _, j, lo, hi => absurd hi (by omega)
  | n + 1, g, start, ys, h, j, lo, hi => by
    simp only [List.range'_succ, List.map_cons, List.flatten_cons, List.mapM_append] at h
    cases hg : (g start).mapM f with
    | none => simp [hg] at h
    | some vs =>
      cases hr : (((List.range' (start + 1) n).map g).flatten).mapM f with
      | none => simp [hg, hr] at h
      | some rs =>
        by_cases jEq : j = start
        · subst jEq; exact ⟨vs, hg⟩
        · exact mapM_flatten_map n g (start + 1) rs hr j (by omega) (by omega)

/-- The operand values of a non-stuck wide row. -/
theorem wide_reads {wop : Prim} {regs : RegFile} {runtime : Runtime World} {m : Nat}
    {process : Process World} (safe : primStep runtime m (c.wide wop) regs process ≠ .stuck) :
    ∃ mv, c.head.read regs = some mv ∧ ∀ j < c.k, ∃ vs, (c.args j).mapM (Operand.read regs) = some vs := by
  unfold primStep at safe
  cases h : (c.wide wop).args.mapM (Operand.read regs) with
  | none => rw [h] at safe; exact absurd rfl safe
  | some all =>
    simp only [wide, List.mapM_cons] at h
    cases hh : c.head.read regs with
    | none => simp [hh] at h
    | some mv =>
      cases hr : ((c.chunks.map (·.2)).flatten).mapM (Operand.read regs) with
      | none => simp [hh, hr] at h
      | some rs =>
        refine ⟨mv, rfl, fun j hj => ?_⟩
        rw [chunks_args, List.range_eq_range'] at hr
        exact mapM_flatten_map c.k c.args 0 rs hr j (Nat.zero_le _) (by omega)


theorem bind_one (regs : RegFile) (d : Nat) (v : FullVal) :
    bindResults regs [d] [v] = some (regs.write d v) := by
  simp [bindResults]

theorem bind_one_inv {regs regs' : RegFile} {d : Nat} {defs : List FullVal}
    (h : bindResults regs [d] defs = some regs') : ∃ v, defs = [v] ∧ regs' = regs.write d v := by
  unfold bindResults at h
  split at h
  · rename_i len
    match defs, len with
    | [v], _ => exact ⟨v, rfl, by simpa using h.symm⟩
  · cases h

variable {c}

theorem acc_pure {runtime : Runtime World} {m : Nat} {wop : Prim} (sem : c.Sem runtime m wop)
    {process : Process World} {mv : FullVal} {vals : Nat → List FullVal} :
    ∀ j < c.k, ∀ vs p tr, c.acc runtime m process mv vals j = .values vs p tr →
      ∃ v, vs = [v] ∧ p = process ∧ tr = []
  | 0, hj, vs, p, tr, h => sem.pure 0 hj _ _ _ _ _ h
  | j + 1, hj, vs, p, tr, h => by
    simp only [acc] at h
    unfold chain1 at h
    split at h
    · exact sem.pure (j + 1) hj _ _ _ _ _ h
    · exact acc_pure sem j (by omega) vs p tr h

theorem mem_wide_args {j : Nat} (hj : j < c.k) {o : Operand} (ho : o ∈ c.args j) :
    o ∈ c.head :: (c.chunks.map (·.2)).flatten := by
  refine List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨c.args j, ?_, ho⟩)
  rw [chunks_args]
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

/-- Operands read the same from any file that agrees off the temporaries. -/
theorem read_same (wf : c.WF) {r1 r2 : RegFile} (agree : Agree (fun r => r ∉ c.temps) r1 r2)
    {o : Operand} (ho : o ∈ c.head :: (c.chunks.map (·.2)).flatten) : o.read r1 = o.read r2 := by
  cases o with
  | param n =>
    cases n with
    | zero => rfl
    | succ s => exact agree s (wf.reads_fresh _ ho s rfl)
  | constant => rfl

theorem args_same (wf : c.WF) {r1 r2 : RegFile} (agree : Agree (fun r => r ∉ c.temps) r1 r2)
    {j : Nat} (hj : j < c.k) : (c.args j).mapM (Operand.read r1) = (c.args j).mapM (Operand.read r2) :=
  mapM_congr' fun o ho => read_same wf agree (mem_wide_args hj ho)

theorem out_temp {j : Nat} (wf : c.WF) (hj : j + 1 < c.k) : c.out j ∈ c.temps := by
  simp only [out, if_neg (Nat.ne_of_lt hj)]
  rw [List.getD_eq_getElem _ _ (by rw [wf.temps_len]; omega)]
  exact List.getElem_mem _

/-- Row `i` on a file that agrees off the temporaries and holds the previous chunk's value. -/
theorem row_step (wf : c.WF) {runtime : Runtime World} {m : Nat} {process : Process World}
    {base regs : RegFile} {mv : FullVal} {vals : Nat → List FullVal}
    (hmv : c.head.read base = some mv)
    (hvals : ∀ j < c.k, (c.args j).mapM (Operand.read base) = some (vals j))
    (agree : Agree (fun r => r ∉ c.temps) regs base) {i : Nat} (hi : i < c.k)
    (prev : i = 0 ∨ ∃ v p tr, regs (c.temps.getD (i - 1) 0) = some v ∧
      c.acc runtime m process mv vals (i - 1) = .values [v] p tr) :
    primStep runtime m (c.row i) regs process =
      toRow (c.acc runtime m process mv vals i) regs (c.out i) := by
  have argsRead : (c.args i).mapM (Operand.read regs) = some (vals i) := by
    rw [args_same wf agree hi]; exact hvals i hi
  cases i with
  | zero =>
    have headRead : c.head.read regs = some mv := by
      rw [read_same wf agree List.mem_cons_self]; exact hmv
    refine primStep_of_reads runtime m (vs := mv :: vals 0) rfl ?_
    simp only [row, cur, ↓reduceIte, List.mapM_cons, headRead, argsRead]
    rfl
  | succ j =>
  rcases prev with h0 | ⟨v, p, tr, hv, hacc⟩
  · exact absurd h0 (Nat.succ_ne_zero j)
  · have curRead : (c.cur (j + 1)).read regs = some v := by
      simp only [cur, if_neg (Nat.succ_ne_zero j), Operand.read, Nat.add_sub_cancel]
      simpa using hv
    rw [primStep_of_reads runtime m (vs := v :: vals (j + 1)) rfl (by
      simp only [row, List.mapM_cons, curRead, argsRead]; rfl)]
    simp only [Nat.add_sub_cancel] at hacc
    show _ = toRow (chain1 (c.acc runtime m process mv vals j) _) regs _
    rw [hacc]
    rfl


/-- The first `i < k` rows: the process is kept, only temporaries are written, and the last one
written holds the chained value. -/
theorem prefix_inv (wf : c.WF) {runtime : Runtime World} {m : Nat} {wop : Prim}
    (sem : c.Sem runtime m wop) {process : Process World} {base : RegFile} {mv : FullVal}
    {vals : Nat → List FullVal} (hmv : c.head.read base = some mv)
    (hvals : ∀ j < c.k, (c.args j).mapM (Operand.read base) = some (vals j)) :
    ∀ i < c.k, ∀ regs p, Prefix runtime m c.rows i base process regs p →
      p = process ∧ Agree (fun r => r ∉ c.temps) regs base ∧
      (i = 0 ∨ ∃ v, regs (c.temps.getD (i - 1) 0) = some v ∧
        c.acc runtime m process mv vals (i - 1) = .values [v] process [])
  | 0, _, regs, p, pre => by
    obtain ⟨rfl, rfl⟩ := pre.deterministic (Prefix.zero runtime m c.rows base process)
    exact ⟨rfl, fun _ _ => rfl, .inl rfl⟩
  | i + 1, hi, regs, p, pre => by
    have hlen : i < c.rows.length := by rw [rows_length]; omega
    obtain ⟨r1, p1, tr, pre1, step⟩ := pre.inv hlen
    obtain ⟨hp1, agree1, prev1⟩ := prefix_inv wf sem hmv hvals i (by omega) r1 p1 pre1
    subst hp1
    rw [rows_getElem c hlen,
      row_step wf hmv hvals agree1 (by omega)
        (prev1.imp id fun ⟨v, hv, hacc⟩ => ⟨v, _, _, hv, hacc⟩)] at step
    unfold toRow at step
    split at step
    · cases step
    · rename_i defs p' tr' hacc
      cases hb : bindResults r1 [c.out i] defs with
      | none => rw [hb] at step; cases step
      | some r =>
        rw [hb] at step
        simp only [RowResult.ok.injEq] at step
        obtain ⟨rfl, rfl, rfl⟩ := step
        obtain ⟨v, rfl, rfl, rfl⟩ := acc_pure sem i (by omega) _ _ _ hacc
        obtain ⟨v', hv', rfl⟩ := bind_one_inv hb
        cases hv'
        have outT := out_temp wf (j := i) (by omega)
        refine ⟨rfl, fun x hx => ?_, .inr ⟨v, ?_, hacc⟩⟩
        · simp only [RegFile.write]
          rw [if_neg (show ¬ (c.out i = x) from fun e => hx (e ▸ outT))]
          exact agree1 x hx
        · simp only [Nat.add_sub_cancel, RegFile.write, out, if_neg (by omega : ¬ i + 1 = c.k)]
          simp
    · cases step


theorem mapM_length {f : Operand → Option FullVal} :
    ∀ {xs : List Operand} {ys : List FullVal}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hr : xs.mapM f with
      | none => simp [hx, hr] at h
      | some rs =>
        simp [hx, hr] at h
        subst h
        simp [mapM_length hr]

theorem mapM_flatten_some {f : Operand → Option FullVal} (g : Nat → List Operand)
    (vals : Nat → List FullVal) :
    ∀ (n start : Nat), (∀ j, start ≤ j → j < start + n → (g j).mapM f = some (vals j)) →
      (((List.range' start n).map g).flatten).mapM f = some (((List.range' start n).map vals).flatten)
  | 0, _, _ => rfl
  | n + 1, start, h => by
    simp only [List.range'_succ, List.map_cons, List.flatten_cons, List.mapM_append]
    rw [h start (le_refl _) (by omega),
      mapM_flatten_some g vals n (start + 1) (fun j lo hi => h j (by omega) (by omega))]
    rfl

/-- The wide row on a file whose operands read `mv` and `vals`. -/
theorem wide_step {runtime : Runtime World} {m : Nat} {wop : Prim} (sem : c.Sem runtime m wop)
    {process : Process World} {regs : RegFile} {mv : FullVal} {vals : Nat → List FullVal}
    (hmv : c.head.read regs = some mv)
    (hvals : ∀ j < c.k, (c.args j).mapM (Operand.read regs) = some (vals j)) :
    primStep runtime m (c.wide wop) regs process =
      toRow (c.acc runtime m process mv vals (c.k - 1)) regs c.dst := by
  rw [primStep_of_reads runtime m (vs := mv :: ((List.range c.k).map vals).flatten) rfl (by
    simp only [wide, List.mapM_cons, hmv, chunks_args, List.range_eq_range']
    rw [mapM_flatten_some c.args vals c.k 0 (fun j _ hj => hvals j (by omega))]
    rfl)]
  simp only [wide]
  rw [sem.chained process mv vals (fun j hj => mapM_length (hvals j hj))]

/-- The first `i < k` rows write only temporaries. -/
theorem prefix_agree (wf : c.WF) {runtime : Runtime World} {m : Nat} {process : Process World}
    {base : RegFile} : ∀ i < c.k, ∀ regs p, Prefix runtime m c.rows i base process regs p →
      Agree (fun r => r ∉ c.temps) regs base
  | 0, _, regs, p, pre => by
    obtain ⟨rfl, rfl⟩ := pre.deterministic (Prefix.zero runtime m c.rows base process)
    exact fun _ _ => rfl
  | i + 1, hi, regs, p, pre => by
    have hlen : i < c.rows.length := by rw [rows_length]; omega
    obtain ⟨r1, p1, _, pre1, step⟩ := pre.inv hlen
    have agree1 := prefix_agree wf i (by omega) r1 p1 pre1
    obtain ⟨_, defs, _, _, hb⟩ := primStep_ok_eval step
    rw [rows_getElem c hlen] at hb
    obtain ⟨v, _, rfl⟩ := bind_one_inv (d := c.out i) hb
    have outT := out_temp wf (j := i) (by omega)
    intro x hx
    simp only [RegFile.write]
    rw [if_neg (show ¬ (c.out i = x) from fun e => hx (e ▸ outT))]
    exact agree1 x hx

/-- **The one-result chains satisfy the chain contract.** -/
theorem contract (wf : c.WF) {runtime : Runtime World} {m : Nat} {wop : Prim}
    (sem : c.Sem runtime m wop) :
    Contract runtime m c.rows (c.k - 1) (c.wide wop) (· ∈ c.temps) where
  w_lt := by rw [rows_length]; have := wf.pos; omega
  rowTrace := by
    intro i h regs process regs' process' tr hstep
    obtain ⟨_, _, _, he, _⟩ := primStep_ok_eval hstep
    rw [rows_getElem c h] at he
    rw [rows_length] at h
    obtain ⟨_, _, _, rfl⟩ := sem.pure i h _ _ _ _ _ he
    rfl
  wideTrace := by
    intro regs process regs' process' tr hstep
    obtain ⟨_, _, _, he, _⟩ := primStep_ok_eval hstep
    obtain ⟨_, _, _, rfl⟩ := sem.widePure _ _ _ _ _ he
    rfl
  before := by
    intro regs wideRegs process reads wideSafe i hi regs' process' pre
    have hk := wf.pos
    obtain ⟨mv, hmvW, hvalsW⟩ := wide_reads c wideSafe
    let vals : Nat → List FullVal := fun j => ((c.args j).mapM (Operand.read wideRegs)).getD []
    have hvW : ∀ j < c.k, (c.args j).mapM (Operand.read wideRegs) = some (vals j) := by
      intro j hj
      obtain ⟨vs, hvs⟩ := hvalsW j hj
      simp only [vals, hvs, Option.getD_some]
    have hv : ∀ j < c.k, (c.args j).mapM (Operand.read regs) = some (vals j) := by
      intro j hj
      rw [← hvW j hj]
      exact mapM_congr' fun o ho => reads o (mem_wide_args hj ho)
    have hm : c.head.read regs = some mv := by rw [reads _ List.mem_cons_self]; exact hmvW
    obtain ⟨hp, agree, prev⟩ := prefix_inv wf sem hm hv i (by omega) regs' process' pre
    subst hp
    have wide := wide_step sem (process := process') hmvW hvW
    have rowEq : ∀ (h : i < c.rows.length), primStep runtime m c.rows[i] regs' process' =
        toRow (c.acc runtime m process' mv vals i) regs' (c.out i) := by
      intro h
      rw [rows_getElem c h]
      exact row_step wf hm hv agree (by omega) (prev.imp id fun ⟨v, hv, hacc⟩ => ⟨v, _, _, hv, hacc⟩)
    have stays : ∀ (notOne : ∀ v p tr, c.acc runtime m process' mv vals i ≠ .values [v] p tr),
        c.acc runtime m process' mv vals (c.k - 1) = c.acc runtime m process' mv vals i := by
      intro notOne
      have := acc_stays c runtime m process' mv vals notOne (c.k - 1 - i)
      rwa [show i + (c.k - 1 - i) = c.k - 1 by omega] at this
    refine ⟨rfl, agree, ?_, ?_⟩
    · intro h e p tr hstep
      rw [rowEq h] at hstep
      unfold toRow at hstep
      split at hstep
      · cases hstep
      · split at hstep <;> cases hstep
      · rename_i e' p' tr' hacc
        cases hstep
        rw [wide, stays (fun v p tr h' => by rw [hacc] at h'; cases h'), hacc]
        rfl
    · intro h hstep
      rw [rowEq h] at hstep
      unfold toRow at hstep
      split at hstep
      · rename_i hacc
        rw [wide, stays (fun v p tr h' => by rw [hacc] at h'; cases h'), hacc]
        rfl
      · rename_i defs p' tr' hacc
        obtain ⟨v, rfl, _, _⟩ := acc_pure sem i (by omega) _ _ _ hacc
        rw [bind_one] at hstep
        cases hstep
      · cases hstep
  after := by
    intro regs wideRegs process reads regsW processW preW
    have hk := wf.pos
    have kEq : c.k - 1 + 1 = c.k := by omega
    -- Every row read its operands.
    have rowReads : ∀ j < c.k, ∃ r p, Prefix runtime m c.rows j regs process r p ∧
        ∃ args, (c.row j).args.mapM (Operand.read r) = some args := by
      intro j hj
      obtain ⟨r2, p2, pre2⟩ := preW.le (j := j + 1) (by omega)
      obtain ⟨r1, p1, _, pre1, step⟩ := pre2.inv (by rw [rows_length]; omega)
      obtain ⟨args, _, hargs, _, _⟩ := primStep_ok_eval step
      rw [rows_getElem c (by rw [rows_length]; omega)] at hargs
      exact ⟨r1, p1, pre1, args, hargs⟩
    -- The operand values, read from `regs`.
    obtain ⟨r0, p0, pre0, args0, hargs0⟩ := rowReads 0 hk
    have e0 := (pre0.deterministic (Prefix.zero runtime m c.rows regs process)).1
    rw [e0] at hargs0
    simp only [row, cur, ↓reduceIte, List.mapM_cons] at hargs0
    obtain ⟨mv, hm⟩ : ∃ mv, c.head.read regs = some mv := by
      cases h : c.head.read regs with
      | none => simp [h] at hargs0
      | some mv => exact ⟨mv, rfl⟩
    let vals : Nat → List FullVal := fun j => ((c.args j).mapM (Operand.read regs)).getD []
    have hv : ∀ j < c.k, (c.args j).mapM (Operand.read regs) = some (vals j) := by
      intro j hj
      obtain ⟨r, p, pre, args, hargs⟩ := rowReads j hj
      have agree := prefix_agree wf j hj r p pre
      simp only [row, List.mapM_cons] at hargs
      obtain ⟨vs, hvs⟩ : ∃ vs, (c.args j).mapM (Operand.read r) = some vs := by
        cases h1 : (c.cur j).read r with
        | none => simp [h1] at hargs
        | some x =>
          cases h2 : (c.args j).mapM (Operand.read r) with
          | none => simp [h1, h2] at hargs
          | some vs => exact ⟨vs, rfl⟩
      rw [← args_same wf agree hj]
      simp only [vals, ← args_same wf agree hj, hvs, Option.getD_some]
    have hmW : c.head.read wideRegs = some mv := by rw [← reads _ List.mem_cons_self]; exact hm
    have hvW : ∀ j < c.k, (c.args j).mapM (Operand.read wideRegs) = some (vals j) := by
      intro j hj
      rw [← hv j hj]
      exact (mapM_congr' fun o ho => reads o (mem_wide_args hj ho)).symm
    -- The last row.
    obtain ⟨r1, p1, tr1, pre1, step⟩ := preW.inv (i := c.k - 1) (by rw [rows_length]; omega)
    obtain ⟨hp1, agree1, prev1⟩ := prefix_inv wf sem hm hv (c.k - 1) (by omega) r1 p1 pre1
    subst hp1
    rw [rows_getElem c (by rw [rows_length]; omega),
      row_step wf hm hv agree1 (by omega)
        (prev1.imp id fun ⟨v, hv, hacc⟩ => ⟨v, _, _, hv, hacc⟩)] at step
    have outD : c.out (c.k - 1) = c.dst := by simp only [out, if_pos kEq]
    unfold toRow at step
    split at step
    · cases step
    · rename_i defs p' tr' hacc
      cases hb : bindResults r1 [c.out (c.k - 1)] defs with
      | none => rw [hb] at step; cases step
      | some r =>
        rw [hb] at step
        simp only [RowResult.ok.injEq] at step
        obtain ⟨rfl, rfl, rfl⟩ := step
        obtain ⟨v, rfl, rfl, rfl⟩ := acc_pure sem (c.k - 1) (by omega) _ _ _ hacc
        obtain ⟨v', hv', rfl⟩ := bind_one_inv hb
        cases hv'
        have wide := wide_step sem (process := p') hmW hvW
        rw [hacc] at wide
        simp only [toRow, bind_one] at wide
        refine ⟨wideRegs.write c.dst v, p', [], wide, ?_, ?_⟩
        · intro j h hw
          rw [rows_length] at h
          omega
        · intro regsN processN preN
          have preN' : Prefix runtime m c.rows (c.k - 1 + 1) regs p' regsN processN := by
            rw [kEq, ← rows_length]; exact preN
          obtain ⟨rfl, rfl⟩ := preN'.deterministic preW
          refine ⟨rfl, fun x hx => ⟨fun hd => ?_, fun hd => ?_⟩⟩
          · simp only [Chain1.wide, List.mem_singleton] at hd
            subst hd
            simp [RegFile.write, outD]
          · simp only [Chain1.wide, List.mem_singleton] at hd
            simp only [RegFile.write, outD, if_neg (Ne.symm hd)]
            exact ⟨agree1 x hx, trivial⟩
    · cases step

end Chain1

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Kinds

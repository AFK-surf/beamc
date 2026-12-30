import BeamcProofs.Top.LiftHopF0Decodes

/-! **The source export table of a projected module (Front C, `EXPORT-ENTRY-F0`).** Both projections
(`projectModule`, `extendedModule`) look an export key up among the module's export entries and
reject repeated keys, so an export resolving to `.function spc` names the PC of every export entry
with that key. -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open private extendedModule from BeamcProofs.Sim.BeamToSsa.LiftGuard
open private exportEntries localFunEntries from BeamcProofs.Frontend.DecodeToFullBeam

private theorem fst_unique {l : List ((Nat × Nat) × Nat)} (nodup : (l.map Prod.fst).Nodup)
    {k : Nat × Nat} {v w : Nat} (hv : (k, v) ∈ l) (hw : (k, w) ∈ l) : v = w := by
  induction l with
  | nil => cases hv
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp hv with h1 | hv' <;> rcases List.mem_cons.mp hw with h2 | hw'
    · exact (Prod.mk.inj (h1.trans h2.symm)).2
    · rw [← h1] at nodup
      exact absurd (List.mem_map.mpr ⟨_, hw', rfl⟩) nodup.1
    · rw [← h2] at nodup
      exact absurd (List.mem_map.mpr ⟨_, hv', rfl⟩) nodup.1
    · exact ih nodup.2 hv' hw'

private theorem mapM_member {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {x : α} (mem : x ∈ xs) : ∃ y ∈ ys, f x = some y := by
  have paired := List.mapM_eq_some_iff_forall₂.mp h
  clear h
  induction paired with
  | nil => cases mem
  | cons hxy _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨y, my, fy⟩ := ih later
      exact ⟨y, List.mem_cons_of_mem _ my, fy⟩

/-- An export entry of the module is in the entry table with its key and label PC. -/
theorem entry_member {ctx : Frontend.Context} {entries : List ((Nat × Nat) × Nat)}
    (h : exportEntries ctx = some entries) {e : beamc_core.beam.ExportEntry}
    (mem : e ∈ ctx.module.exports.val) {n : Nat}
    (named : Frontend.atomId ctx.link ctx.module e.fun_atom.val = some n) :
    ∃ pc, ctx.pc e.label.val = some pc ∧ ((n, e.arity.val), pc) ∈ entries := by
  unfold exportEntries at h
  obtain ⟨y, my, fy⟩ := mapM_member h mem
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, named, Option.pure_def, Option.some.injEq] at fy
  obtain ⟨n', rfl, pc, hpc, rfl⟩ := fy
  exact ⟨pc, hpc, my⟩

/-- A key the entry table resolves to `pc` is the key of an entry with that PC. -/
private theorem found_member {entries : List ((Nat × Nat) × Nat)} {key : Nat × Nat} {pc : Nat}
    (h : entries.findSome? (fun (k, pc) => if k = key then some pc else none) = some pc) :
    (key, pc) ∈ entries := by
  obtain ⟨⟨k, pc'⟩, mem, fx⟩ := List.exists_of_findSome?_eq_some h
  simp only at fx
  split at fx
  · rename_i same
    subst same
    obtain rfl := Option.some.inj fx
    exact mem
  · cases fx

/-- **The source export of a projected module.** If its export table resolves `(modAtom, n, a)` to
`.function spc`, every export entry named `n` with arity `a` has label PC `spc`. -/
theorem projectSource_export {link : Frontend.Linkage} {m : beamc_core.beam.BeamModule}
    {literals : List (Option FullVal)} {source : LiftGuard.SourceProgram} {ctx : Frontend.Context}
    (projected : LiftGuard.projectSource link m literals = some source)
    (context : Frontend.moduleContext link m literals = some ctx)
    {n a spc : Nat} (exported : source.tables.exports ctx.modAtom n a = .function spc)
    {e : beamc_core.beam.ExportEntry} (mem : e ∈ m.exports.val)
    (named : Frontend.atomId link m e.fun_atom.val = some n) (arity : e.arity.val = a) :
    ctx.pc e.label.val = some spc := by
  have ctxModule : ctx.module = m := moduleContext_module context
  have ctxLink : ctx.link = link := by
    unfold Frontend.moduleContext at context
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at context
    obtain ⟨_, _, rfl⟩ := context
    rfl
  -- the entry table, its repeated-key check and the lookup the table makes
  have core : ∀ entries : List ((Nat × Nat) × Nat), exportEntries ctx = some entries →
      (entries.map Prod.fst).Nodup →
      entries.findSome? (fun (k, pc) => if k = (n, a) then some pc else none) = some spc →
      ctx.pc e.label.val = some spc := by
    intro entries run nodup found
    obtain ⟨pc, hpc, member⟩ := entry_member run (by rw [ctxModule]; exact mem)
      (by rw [ctxLink, ctxModule]; exact named)
    rw [arity] at member
    rw [hpc, fst_unique nodup member (found_member found)]
  cases source with
  | extended tables code =>
    unfold LiftGuard.projectSource at projected
    split at projected
    · cases projected
    unfold extendedModule at projected
    split at projected
    · cases projected
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
    obtain ⟨ctx', hctx, rows, _, entries, hentries, _, _, projected⟩ := projected
    rw [context] at hctx
    obtain rfl := Option.some.inj hctx
    split at projected
    · cases projected
    rename_i nodup
    simp only [Option.pure_def, Option.some.injEq] at projected
    obtain ⟨rfl, -⟩ := LiftGuard.SourceProgram.extended.inj projected
    simp only [LiftGuard.SourceProgram.tables] at exported
    split at exported
    · cases exported
    simp only [ite_true, List.findSome?_toArray] at exported
    split at exported
    · rename_i pc found
      cases exported
      exact core entries hentries (by simpa using nodup) found
    · first | cases exported | (split at exported <;> cases exported)
  | reference p =>
    unfold LiftGuard.projectSource at projected
    split at projected
    · rename_i original reference
      cases projected
      unfold Frontend.projectModule at reference
      split at reference
      · cases reference
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at reference
      obtain ⟨ctx', hctx, _, _, entries, hentries, _, _, reference⟩ := reference
      rw [context] at hctx
      obtain rfl := Option.some.inj hctx
      split at reference
      · cases reference
      rename_i nodup
      simp only [Option.pure_def, Option.some.injEq] at reference
      subst reference
      simp only [LiftGuard.SourceProgram.tables] at exported
      split at exported
      · cases exported
      simp only [ite_true, List.findSome?_toArray] at exported
      split at exported
      · rename_i pc found
        cases exported
        exact core entries hentries (by simpa using nodup) found
      · first | cases exported | (split at exported <;> cases exported)
    · unfold extendedModule at projected
      split at projected
      · cases projected
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
      obtain ⟨_, _, _, _, _, _, _, _, projected⟩ := projected
      split at projected <;> simp at projected

/-! ### The source closure table (`CALLEE-ENTRY-INDIRECT`, local branch)

Both projections build the closure table from the module's FunT, each entry at the PC of its
label, so an entry of the table is a FunT entry's, at its label PC. -/

private theorem fun_lookup {ctx : Frontend.Context} :
    ∀ {fs : List beamc_core.beam.FunEntry} {r : List (Nat × LocalFunEntry)},
      fs.mapM (fun f => do
        let pc ← ctx.pc f.label.val
        return (f.index.val, (⟨pc, ⟨f.arity.val - f.num_free.val, f.num_free.val⟩⟩ : LocalFunEntry))) = some r →
      ∀ {index : Nat} {e : LocalFunEntry}, r.lookup index = some e →
        ∃ fe ∈ fs, fe.index.val = index ∧ ctx.pc fe.label.val = some e.pc ∧
          e.signature = ⟨fe.arity.val - fe.num_free.val, fe.num_free.val⟩
  | [], r, h, index, e, hl => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp at hl
  | x :: xs, r, h, index, e, hl => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    obtain ⟨pc, hpc, rfl⟩ := hy
    rw [List.lookup_cons] at hl
    split at hl
    · rename_i hi
      obtain rfl := Option.some.inj hl
      have : index = x.index.val := by simpa using hi
      subst this
      exact ⟨x, List.mem_cons_self, rfl, hpc, rfl⟩
    · obtain ⟨fe, inside, rest⟩ := fun_lookup hys hl
      exact ⟨fe, List.mem_cons_of_mem _ inside, rest⟩

private theorem fun_lookup_some {ctx : Frontend.Context} :
    ∀ {fs : List beamc_core.beam.FunEntry} {r : List (Nat × LocalFunEntry)},
      fs.mapM (fun f => do
        let pc ← ctx.pc f.label.val
        return (f.index.val, (⟨pc, ⟨f.arity.val - f.num_free.val, f.num_free.val⟩⟩ : LocalFunEntry))) = some r →
      ∀ {fe : beamc_core.beam.FunEntry}, fe ∈ fs → ∃ e, r.lookup fe.index.val = some e
  | [], r, h, fe, mem => by simp at mem
  | x :: xs, r, h, fe, mem => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    obtain ⟨pc, hpc, rfl⟩ := hy
    rw [List.lookup_cons]
    split
    · exact ⟨_, rfl⟩
    · rename_i differ
      rcases List.mem_cons.mp mem with rfl | later
      · simp at differ
      · exact fun_lookup_some hys later

/-- **The source closure table of a projected module.** An entry at `(modAtom, index)` is the FunT
entry with that index, at its label's PC, with signature `(arity - num_free, num_free)`. -/
theorem projectSource_fun {link : Frontend.Linkage} {m : beamc_core.beam.BeamModule}
    {literals : List (Option FullVal)} {source : LiftGuard.SourceProgram} {ctx : Frontend.Context}
    (projected : LiftGuard.projectSource link m literals = some source)
    (context : Frontend.moduleContext link m literals = some ctx)
    {index : Nat} {e : LocalFunEntry} (found : source.tables.funs ctx.modAtom index = some e) :
    ∃ fe ∈ m.funs.val, fe.index.val = index ∧ ctx.pc fe.label.val = some e.pc ∧
      e.signature = ⟨fe.arity.val - fe.num_free.val, fe.num_free.val⟩ := by
  have ctxModule : ctx.module = m := moduleContext_module context
  have core : ∀ funs, localFunEntries ctx = some funs → funs.lookup index = some e →
      ∃ fe ∈ m.funs.val, fe.index.val = index ∧ ctx.pc fe.label.val = some e.pc ∧
        e.signature = ⟨fe.arity.val - fe.num_free.val, fe.num_free.val⟩ := by
    intro funs run hit
    unfold localFunEntries at run
    rw [← ctxModule]
    exact fun_lookup run hit
  cases source with
  | extended tables code =>
    unfold LiftGuard.projectSource at projected
    split at projected
    · cases projected
    unfold extendedModule at projected
    split at projected
    · cases projected
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
    obtain ⟨ctx', hctx, rows, _, entries, _, funs, hfuns, projected⟩ := projected
    rw [context] at hctx
    obtain rfl := Option.some.inj hctx
    split at projected
    · cases projected
    simp only [Option.pure_def, Option.some.injEq] at projected
    obtain ⟨rfl, -⟩ := LiftGuard.SourceProgram.extended.inj projected
    simp only [LiftGuard.SourceProgram.tables] at found
    simp only [ite_true, ↓reduceIte] at found
    exact core funs hfuns found
  | reference p =>
    unfold LiftGuard.projectSource at projected
    split at projected
    · rename_i original reference
      cases projected
      unfold Frontend.projectModule at reference
      split at reference
      · cases reference
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at reference
      obtain ⟨ctx', hctx, _, _, _, _, funs, hfuns, reference⟩ := reference
      rw [context] at hctx
      obtain rfl := Option.some.inj hctx
      split at reference
      · cases reference
      simp only [Option.pure_def, Option.some.injEq] at reference
      subst reference
      simp only [LiftGuard.SourceProgram.tables] at found
      simp only [ite_true, ↓reduceIte] at found
      exact core funs hfuns found
    · unfold extendedModule at projected
      split at projected
      · cases projected
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
      obtain ⟨_, _, _, _, _, _, _, _, projected⟩ := projected
      split at projected <;> simp at projected

/-- **A FunT entry has a source closure table entry** (the converse of `projectSource_fun`): a
projected module's closure table has an entry at every FunT index. -/
theorem projectSource_fun_of_mem {link : Frontend.Linkage} {m : beamc_core.beam.BeamModule}
    {literals : List (Option FullVal)} {source : LiftGuard.SourceProgram} {ctx : Frontend.Context}
    (projected : LiftGuard.projectSource link m literals = some source)
    (context : Frontend.moduleContext link m literals = some ctx)
    {fe : beamc_core.beam.FunEntry} (member : fe ∈ m.funs.val) :
    ∃ e, source.tables.funs ctx.modAtom fe.index.val = some e := by
  have ctxModule : ctx.module = m := moduleContext_module context
  have core : ∀ funs, localFunEntries ctx = some funs → ∃ e, funs.lookup fe.index.val = some e := by
    intro funs run
    unfold localFunEntries at run
    rw [ctxModule] at run
    exact fun_lookup_some run member
  cases source with
  | extended tables code =>
    unfold LiftGuard.projectSource at projected
    split at projected
    · cases projected
    unfold extendedModule at projected
    split at projected
    · cases projected
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
    obtain ⟨ctx', hctx, rows, _, entries, _, funs, hfuns, projected⟩ := projected
    rw [context] at hctx
    obtain rfl := Option.some.inj hctx
    split at projected
    · cases projected
    simp only [Option.pure_def, Option.some.injEq] at projected
    obtain ⟨rfl, -⟩ := LiftGuard.SourceProgram.extended.inj projected
    simp only [LiftGuard.SourceProgram.tables, ite_true, ↓reduceIte]
    exact core funs hfuns
  | reference p =>
    unfold LiftGuard.projectSource at projected
    split at projected
    · rename_i original reference
      cases projected
      unfold Frontend.projectModule at reference
      split at reference
      · cases reference
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at reference
      obtain ⟨ctx', hctx, _, _, _, _, funs, hfuns, reference⟩ := reference
      rw [context] at hctx
      obtain rfl := Option.some.inj hctx
      split at reference
      · cases reference
      simp only [Option.pure_def, Option.some.injEq] at reference
      subst reference
      simp only [LiftGuard.SourceProgram.tables, ite_true, ↓reduceIte]
      exact core funs hfuns
    · unfold extendedModule at projected
      split at projected
      · cases projected
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at projected
      obtain ⟨_, _, _, _, _, _, _, _, projected⟩ := projected
      split at projected <;> simp at projected
end BeamcProofs.Top.LiftHopGeneric

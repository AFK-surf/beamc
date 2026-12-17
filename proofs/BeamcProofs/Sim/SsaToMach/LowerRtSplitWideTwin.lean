/-
L1 (stage 101, Route B): the programs with the split function `g` and with the padded function `u`
in the same slot link alike.

`g` and `u` have `f`'s header (but the value types) and the same block layout, so both programs
place every function at the same PC, and their links agree in the sense of `LinkCongr.LinkAgree`.
-/
import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideLink
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideCongr
import BeamcProofs.Opt.Extracted.PipelineFunction
import BeamcProofs.Opt.Extracted.CoreToFullSsaLink

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Twin

open Aeneas Aeneas.Std BeamcCore.Opt
open BeamcProofs.Spec BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open LinkCongr Congr

open private placeFunctions findEntry moduleLayout callee closureEntries captureCounts exportId
  from BeamcProofs.Opt.Extracted.CoreToFullSsa

/-- `g` in one program, `u` in the other, the same function elsewhere. -/
def Twin (g u : ssa.SsaFunction) (a b : ssa.SsaFunction) : Prop := a = b ∨ (a = g ∧ b = u)

/-- The parts of `g` and `u` the layout and the link read agree. -/
structure TwinFns (g u : ssa.SsaFunction) : Prop where
  layout : SameLayout g u
  id : u.id = g.id
  mod : u.mod_atom = g.mod_atom
  fun_atom : u.fun_atom = g.fun_atom
  conv : u.conv = g.conv
  params : u.param_types = g.param_types
  rets : u.ret_types = g.ret_types

theorem twin_set {g u : ssa.SsaFunction} (l : List ssa.SsaFunction) (i : Nat) :
    List.Forall₂ (Twin g u) (l.set i g) (l.set i u) := by
  induction l generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => exact .cons (.inr ⟨rfl, rfl⟩) (by
        induction xs with
        | nil => exact .nil
        | cons y ys _ => exact List.forall₂_same.mpr (fun z _ => .inl rfl))
    | succ i => exact .cons (.inl rfl) (ih i)

theorem twin_filter {g u : ssa.SsaFunction} (t : TwinFns g u) (m : Nat) :
    ∀ {l1 l2 : List ssa.SsaFunction}, List.Forall₂ (Twin g u) l1 l2 →
      List.Forall₂ (Twin g u) (l1.filter fun f => f.mod_atom.val == m) (l2.filter fun f => f.mod_atom.val == m)
  | [], [], .nil => .nil
  | a :: xs, b :: ys, .cons r rest => by
    have same : (a.mod_atom.val == m) = (b.mod_atom.val == m) := by
      rcases r with rfl | ⟨rfl, rfl⟩
      · rfl
      · rw [t.mod]
    simp only [List.filter_cons, same]
    split
    · exact .cons r (twin_filter t m rest)
    · exact twin_filter t m rest

theorem twin_blockPc {g u : ssa.SsaFunction} (t : TwinFns g u) {a b : ssa.SsaFunction} (r : Twin g u a b)
    (pc : Nat) : blockPc b pc b.blocks.val.length = blockPc a pc a.blocks.val.length := by
  rcases r with rfl | ⟨rfl, rfl⟩
  · rfl
  · rw [t.layout.len]; exact t.layout.blockPc pc _

theorem twin_place {g u : ssa.SsaFunction} (t : TwinFns g u) :
    ∀ {l1 l2 : List ssa.SsaFunction}, List.Forall₂ (Twin g u) l1 l2 → ∀ pc,
      List.Forall₂ (fun x y => Twin g u x.1 y.1 ∧ x.2 = y.2) (placeFunctions l1 pc) (placeFunctions l2 pc)
  | [], [], .nil, _ => .nil
  | a :: xs, b :: ys, .cons r rest, pc => by
    simp only [placeFunctions]
    rw [twin_blockPc t r pc]
    exact .cons ⟨r, rfl⟩ (twin_place t rest _)

theorem twin_id {g u : ssa.SsaFunction} (t : TwinFns g u) {a b : ssa.SsaFunction} (r : Twin g u a b) :
    b.id = a.id := by
  rcases r with rfl | ⟨rfl, rfl⟩
  · rfl
  · exact t.id

theorem twin_findEntry {g u : ssa.SsaFunction} (t : TwinFns g u) :
    ∀ {l1 l2 : List (ssa.SsaFunction × Nat)}, List.Forall₂ (fun x y => Twin g u x.1 y.1 ∧ x.2 = y.2) l1 l2 →
      ∀ id, findEntry l2 id = findEntry l1 id
  | [], [], .nil, _ => rfl
  | a :: xs, b :: ys, .cons ⟨r, e⟩ rest, id => by
    simp only [findEntry, List.findSome?_cons] at *
    rw [twin_id t r, e]
    split
    · rfl
    · exact twin_findEntry t rest id

/-- Two programs whose functions are `L` with `g`, resp. `u`, in slot `i`, and which agree on
everything else the link reads. -/
structure TwinProgs (g u : ssa.SsaFunction) (pg pu : ssa.SsaProgram) : Prop where
  fns : TwinFns g u
  list : ∃ (L : List ssa.SsaFunction) (i : Nat), pg.functions.val = L.set i g ∧ pu.functions.val = L.set i u
  exports : pu.exports = pg.exports
  literals : pu.literals = pg.literals
  records : pu.records = pg.records
  captures : captureCounts pu = captureCounts pg

theorem TwinProgs.get {g u : ssa.SsaFunction} {pg pu : ssa.SsaProgram} (t : TwinProgs g u pg pu) (k : Nat) :
    pu.functions.val[k]? = pg.functions.val[k]? ∨
      (pg.functions.val[k]? = some g ∧ pu.functions.val[k]? = some u) := by
  obtain ⟨L, i, hg, hu⟩ := t.list
  rw [hg, hu]
  by_cases e : k = i
  · subst e
    by_cases lt : k < L.length
    · exact .inr ⟨by simp [lt], by simp [lt]⟩
    · exact .inl (by rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)])
  · exact .inl (by rw [List.getElem?_set_ne (Ne.symm e), List.getElem?_set_ne (Ne.symm e)])

theorem TwinProgs.layout {g u : ssa.SsaFunction} {pg pu : ssa.SsaProgram} (t : TwinProgs g u pg pu) (m : Nat) :
    List.Forall₂ (fun x y => Twin g u x.1 y.1 ∧ x.2 = y.2) (moduleLayout pg m) (moduleLayout pu m) := by
  obtain ⟨L, i, hg, hu⟩ := t.list
  unfold moduleLayout
  rw [hg, hu]
  exact twin_place t.fns (twin_filter t.fns m (twin_set L i)) 0

theorem TwinProgs.findEntry_eq {g u : ssa.SsaFunction} {pg pu : ssa.SsaProgram} (t : TwinProgs g u pg pu)
    (m : Nat) (id : ssa.FuncId) : findEntry (moduleLayout pu m) id = findEntry (moduleLayout pg m) id :=
  twin_findEntry t.fns (t.layout m) id

/-- **The two links agree.** -/
theorem TwinProgs.closureFunction_eq {g u : ssa.SsaFunction} {pg pu : ssa.SsaProgram}
    (t : TwinProgs g u pg pu) (funIndex : Option FunIndexTable) (m key : Nat) :
    closureFunction pu funIndex m key = closureFunction pg funIndex m key := by
  cases funIndex with
  | none => rfl
  | some table =>
    obtain ⟨L, i, hg, hu⟩ := t.list
    have keys : pu.functions.val.map (fun h => (h.mod_atom.val, h.id.val)) =
        pg.functions.val.map (fun h => (h.mod_atom.val, h.id.val)) := by
      rw [hg, hu, List.map_set, List.map_set, t.fns.id, t.fns.mod]
    have pick : ∀ q : ssa.SsaProgram, closureFunction q (some table) m key =
        (((q.functions.val.map (fun h => (h.mod_atom.val, h.id.val))).find?
          fun k => k.1 = m ∧ (table m k.2).map Prod.fst = some key).map Prod.snd).getD
          q.functions.val.length := by
      intro q
      simp only [closureFunction]
      rw [List.find?_map, Option.map_map]
      rfl
    have length : pu.functions.val.length = pg.functions.val.length := by
      rw [hg, hu, List.length_set, List.length_set]
    rw [pick pu, pick pg, keys, length]

theorem TwinProgs.link {g u : ssa.SsaFunction} {pg pu : ssa.SsaProgram} (t : TwinProgs g u pg pu)
    {funIndex : Option FunIndexTable} :
    LinkAgree (programLink pg funIndex) (programLink pu funIndex) where
  exportId := by
    funext m n a
    simp only [programLink, exportId, t.exports]
  funs := by
    funext m index
    simp only [programLink, closureEntries, t.captures, t.closureFunction_eq]
    rcases t.get (closureFunction pg funIndex m index) with e | ⟨eg, eu⟩
    · rw [e]
      first | rfl | (simp only [Option.bind_eq_bind, t.findEntry_eq]; done) | simp [t.findEntry_eq]
    · rw [eg, eu]
      simp only [Option.bind_eq_bind, Option.bind_some, t.fns.id, t.fns.mod, t.fns.params, t.fns.conv,
        t.findEntry_eq]
  literal := by
    funext id
    simp only [programLink, literalTable_congr t.literals t.records]
  none_iff := by
    intro id
    simp only [programLink]
    unfold callee
    rcases t.get id.val with e | ⟨eg, eu⟩
    · rw [e]
      simp only [Option.bind_eq_bind, t.findEntry_eq]
    · rw [eg, eu]
      simp only [Option.bind_eq_bind, Option.bind_some, t.fns.id, t.fns.mod, t.findEntry_eq]
      by_cases hne : g.id.val ≠ id.val
      · simp [hne]
      · simp only [hne, ite_false]
        cases findEntry (moduleLayout pg g.mod_atom.val) id <;> simp
  some := by
    intro id a pc h
    simp only [programLink] at h ⊢
    unfold callee at h ⊢
    rcases t.get id.val with e | ⟨eg, eu⟩
    · rw [e]
      refine ⟨a, ?_, rfl, rfl, rfl, rfl, rfl⟩
      simpa only [Option.bind_eq_bind, t.findEntry_eq] using h
    · rw [eg] at h
      rw [eu]
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · cases h
      · rename_i ne
        rw [Option.bind_eq_some_iff] at h
        obtain ⟨pc', hpc, hp⟩ := h
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        refine ⟨u, ?_, t.fns.params, t.fns.rets, t.fns.conv, t.fns.mod, t.fns.fun_atom⟩
        simp only [Option.bind_eq_bind, Option.bind_some, t.fns.id, t.fns.mod, t.findEntry_eq, if_neg ne, hpc]
        rfl

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ a ∈ l1, ∃ b ∈ l2, R a b
  | [], [], .nil, _, h => by cases h
  | x :: xs, y :: ys, .cons r rest, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨y, List.mem_cons_self, r⟩
    · obtain ⟨b, hb, rb⟩ := forall₂_mem_left rest a h
      exact ⟨b, List.mem_cons_of_mem _ hb, rb⟩

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ b ∈ l2, ∃ a ∈ l1, R a b
  | [], [], .nil, _, h => by cases h
  | x :: xs, y :: ys, .cons r rest, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨x, List.mem_cons_self, r⟩
    · obtain ⟨a, ha, ra⟩ := forall₂_mem_right rest b h
      exact ⟨a, List.mem_cons_of_mem _ ha, ra⟩

theorem twin_placedEnd {g u : ssa.SsaFunction} (t : TwinFns g u) :
    ∀ {l1 l2 : List ssa.SsaFunction}, List.Forall₂ (Twin g u) l1 l2 → ∀ pc,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.placedEnd l2 pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.placedEnd l1 pc
  | [], [], .nil, _ => rfl
  | a :: xs, b :: ys, .cons r rest, pc => by
    simp only [BeamcProofs.Opt.Extracted.CoreToFullSsa.placedEnd, List.foldl_cons] at *
    rw [twin_blockPc t r pc]
    exact twin_placedEnd t rest _

theorem placed_mem {f : ssa.SsaFunction} {base : Nat} :
    ∀ {fs : List ssa.SsaFunction} {start : Nat}, (f, base) ∈ placeFunctions fs start → f ∈ fs
  | [], _, h => by simp [placeFunctions] at h
  | x :: xs, start, h => by
    simp only [placeFunctions, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, -⟩ | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (placed_mem h)

theorem TwinProgs.mods {g u : ssa.SsaFunction} {pg pu : ssa.SsaProgram} (t : TwinProgs g u pg pu) :
    pu.functions.val.map (·.mod_atom.val) = pg.functions.val.map (·.mod_atom.val) := by
  obtain ⟨L, i, hg, hu⟩ := t.list
  rw [hg, hu]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_set]
  split <;> simp [t.fns.mod]

/-- **The two translations agree outside the placements of `g` / `u`.** -/
theorem TwinProgs.blocks {g u : ssa.SsaFunction} {pg pu : ssa.SsaProgram} (t : TwinProgs g u pg pu)
    {external : FullMachine.Exports} {T U : FullSsa.Program}
    (hT : program (funIndex := none) pg external = some T) (hU : program (funIndex := none) pu external = some U) (m pc : Nat) :
    (U.blocks m)[pc]? = (T.blocks m)[pc]? ∨
      ∃ base arrT arrU, (g, base) ∈ moduleLayout pg m ∧ (u, base) ∈ moduleLayout pu m ∧ base ≤ pc ∧
        function g base (fun _ => none) (programLink (funIndex := none) pg) = some arrT ∧
        function u base (fun _ => none) (programLink (funIndex := none) pu) = some arrU ∧
        (T.blocks m)[pc]? = arrT[pc - base]? ∧ (U.blocks m)[pc]? = arrU[pc - base]? := by
  rw [program_eq_with] at hT hU
  have sizeT := programWith_module_size referenceMember_sized hT m
  have sizeU := programWith_module_size referenceMember_sized hU m
  have sameSize : (U.blocks m).size = (T.blocks m).size := by
    rw [sizeT, sizeU]
    obtain ⟨L, i, hg, hu⟩ := t.list
    unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.layoutFunctions
    rw [hg, hu]
    exact twin_placedEnd t.fns (twin_filter t.fns m (twin_set L i)) 0
  cases hread : (T.blocks m)[pc]? with
  | none =>
    left
    have : (T.blocks m).size ≤ pc := by
      by_contra lt; simp [Array.getElem?_eq_getElem (by omega : pc < (T.blocks m).size)] at hread
    exact Array.getElem?_eq_none (by omega)
  | some actual =>
    obtain ⟨a, base, rows, -, amod, placed, lowered, within, atOffset⟩ := programWith_pc_origin
      referenceMember_sized hT hread
    obtain ⟨⟨b, base'⟩, placedU, r, e⟩ := forall₂_mem_left (t.layout m) (a, base) placed
    simp only at r e
    subst e
    have bmod : b.mod_atom.val = m := by
      rcases r with rfl | ⟨rfl, rfl⟩
      · exact amod
      · rw [t.fns.mod]; exact amod
    have inU : b ∈ pu.functions.val := by
      unfold moduleLayout at placedU
      exact (List.mem_filter.mp (placed_mem placedU)).1
    have atU : ModuleFunctionAt pu b base := by
      unfold ModuleFunctionAt; rw [bmod]; exact placedU
    obtain ⟨rowsU, loweredU, readU⟩ := programWith_function_at referenceMember_sized hU inU atU
    rw [bmod] at readU
    have sizes : rowsU.size = rows.size := by
      have s1 := referenceMember_sized _ _ _ _ _ lowered
      have s2 := referenceMember_sized _ _ _ _ _ loweredU
      rw [twin_blockPc t.fns r base] at s2
      omega
    have off : pc - base < rows.size := (Array.getElem?_eq_some_iff.mp atOffset).1
    have hU' : (U.blocks m)[pc]? = rowsU[pc - base]? := by
      have := readU (pc - base) (by omega)
      rwa [Nat.add_sub_cancel' within] at this
    rcases r with rfl | ⟨rfl, rfl⟩
    · left
      have : rowsU = rows := by
        simp only [referenceMember] at lowered loweredU
        rw [function_link_congr t.link] at loweredU
        exact Option.some.inj (loweredU.symm.trans lowered)
      rw [hU', this]
      exact atOffset
    · right
      exact ⟨base, rows, rowsU, placed, placedU, within, lowered, loweredU, atOffset.symm, hU'⟩

end BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Twin

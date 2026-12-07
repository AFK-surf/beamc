import BeamcProofs.Opt.Extracted.CoreToFullSsa

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Internal

private theorem blockPc_add_shift (f : ssa.SsaFunction) (base d index : Nat) :
    blockPc f (base + d) index = blockPc f base index + d := by
  unfold blockPc
  generalize hxs : f.blocks.val.take index = xs
  clear hxs
  induction xs generalizing base with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.foldl_cons]
    have h1 : base + d + b.instrs.val.length + 1 = (base + b.instrs.val.length + 1) + d := by omega
    rw [h1, ih]

theorem blockPc_eq_add_zero_local (f : ssa.SsaFunction) (base index : Nat) :
    blockPc f base index = base + blockPc f 0 index := by
  have h := blockPc_add_shift f 0 base index
  simp only [Nat.zero_add] at h
  omega

private theorem list_mapM_length_local {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs' ih =>
    cases ha : f a with
    | none => simp [List.mapM_cons, ha] at h
    | some b =>
      cases hxs : xs'.mapM f with
      | none => simp [List.mapM_cons, ha, hxs] at h
      | some bs =>
        simp only [List.mapM_cons, ha, hxs, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        subst h; simp [ih hxs]

theorem function_size_eq_blockPc0 {f : ssa.SsaFunction} {base : Nat}
    {loc : ssa.FuncId → Option Nat} {link : Link} {arr : Array Block}
    (hfunc : function f base loc link = some arr) :
    arr.size = blockPc f 0 f.blocks.val.length := by
  unfold function at hfunc
  cases hentry : f.blocks.val.head? with
  | none => rw [hentry] at hfunc; cases hfunc
  | some entryBlk =>
    simp only [hentry, Option.bind_eq_bind, Option.bind_some] at hfunc
    cases hmap : f.blocks.val.mapM (fun b => block f base entryBlk.params.val loc b link) with
    | none => simp [hmap] at hfunc
    | some blks =>
      simp only [hmap, Option.bind_some, Option.pure_def, Option.some.injEq] at hfunc
      subst arr
      have hlen : ∀ (xs : List ssa.SsaBlock) (ys : List (List Block)),
          xs.mapM (fun b => block f base entryBlk.params.val loc b link) = some ys →
          ys.flatten.length = xs.foldl (fun acc b => acc + b.instrs.val.length + 1) 0 := by
        intro xs
        induction xs with
        | nil => intro ys h; cases h; rfl
        | cons x rest ih =>
          intro ys h
          cases hx : block f base entryBlk.params.val loc x link with
          | none => simp [List.mapM_cons, hx] at h
          | some bx =>
            cases hrest : rest.mapM (fun b => block f base entryBlk.params.val loc b link) with
            | none => simp [List.mapM_cons, hx, hrest] at h
            | some bys =>
              simp only [List.mapM_cons, hx, hrest, Option.bind_eq_bind, Option.bind_some,
                Option.pure_def, Option.some.injEq] at h
              subst ys
              have hbxLen : bx.length = x.instrs.val.length + 1 := by
                unfold block at hx
                cases hm : x.instrs.val.mapM (fun i => instr f base entryBlk.params.val i link) with
                | none => simp [hm] at hx
                | some body =>
                  simp only [hm, Option.bind_eq_bind, Option.bind_some] at hx
                  cases ht : term f base entryBlk.params.val loc x.term link with
                  | none => simp [ht] at hx
                  | some last =>
                    simp only [ht, Option.bind_some, Option.pure_def, Option.some.injEq] at hx
                    subst bx; simp [list_mapM_length_local hm]
              have hshift : ∀ (zs : List ssa.SsaBlock) (k : Nat),
                  zs.foldl (fun acc b => acc + b.instrs.val.length + 1) k =
                    k + zs.foldl (fun acc b => acc + b.instrs.val.length + 1) 0 := by
                intro zs; induction zs with
                | nil => intro k; simp
                | cons z zs' ihz =>
                  intro k; simp only [List.foldl_cons, Nat.zero_add]
                  rw [ihz (k + z.instrs.val.length + 1), ihz (z.instrs.val.length + 1)]; omega
              simp only [List.flatten_cons, List.length_append, hbxLen, List.foldl_cons, Nat.zero_add]
              rw [ih bys hrest, hshift rest (x.instrs.val.length + 1)]
      unfold blockPc
      rw [List.take_of_length_le (Nat.le_refl _)]
      exact hlen f.blocks.val blks hmap

def funcsSpan (fs : List ssa.SsaFunction) (pc : Nat) : Nat :=
  fs.foldl (fun acc f => blockPc f acc f.blocks.val.length) pc

theorem funcsSpan_add (fs : List ssa.SsaFunction) (pc d : Nat) :
    funcsSpan fs (pc + d) = funcsSpan fs pc + d := by
  unfold funcsSpan
  induction fs generalizing pc with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.foldl_cons, blockPc_add_shift]
    exact ih _

private theorem funcsSpan_ge (fs : List ssa.SsaFunction) (pc : Nat) :
    pc ≤ funcsSpan fs pc := by
  have h := funcsSpan_add fs 0 pc
  simp only [Nat.zero_add] at h
  omega

theorem placeFunctions_shift (fs : List ssa.SsaFunction) (pc d : Nat) :
    placeFunctions fs (pc + d) = (placeFunctions fs pc).map (fun (f, b) => (f, b + d)) := by
  induction fs generalizing pc with
  | nil => rfl
  | cons f rest ih =>
    simp only [placeFunctions, List.map_cons, blockPc_add_shift]
    exact congrArg _ (ih _)

theorem placeFunctions_append (xs ys : List ssa.SsaFunction) (pc : Nat) :
    placeFunctions (xs ++ ys) pc = placeFunctions xs pc ++ placeFunctions ys (funcsSpan xs pc) := by
  induction xs generalizing pc with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.cons_append, placeFunctions, funcsSpan, List.foldl_cons]
    exact congrArg _ (ih _)

theorem placeFunctions_mem_bounds {fs : List ssa.SsaFunction} {pc : Nat}
    {g : ssa.SsaFunction} {b : Nat} (h : (g, b) ∈ placeFunctions fs pc) :
    pc ≤ b ∧ b + blockPc g 0 g.blocks.val.length ≤ funcsSpan fs pc := by
  induction fs generalizing pc with
  | nil => simp [placeFunctions] at h
  | cons f rest ih =>
    simp only [placeFunctions, List.mem_cons] at h
    rcases h with hEq | hrest
    · cases hEq
      have hge := funcsSpan_ge rest (blockPc g b g.blocks.val.length)
      have h1 : blockPc g b g.blocks.val.length = b + blockPc g 0 g.blocks.val.length :=
        blockPc_eq_add_zero_local g b g.blocks.val.length
      exact ⟨Nat.le_refl _, by rw [← h1]; exact hge⟩
    · obtain ⟨h1, h2⟩ := ih hrest
      have hge : pc ≤ blockPc f pc f.blocks.val.length := by
        rw [blockPc_eq_add_zero_local]; omega
      exact ⟨Nat.le_trans hge h1, by simpa [funcsSpan] using h2⟩

private theorem array_foldl_append_size (arrs : List (Array Block)) (acc : Array Block) :
    (arrs.foldl (· ++ ·) acc).size = acc.size + (arrs.map Array.size).sum := by
  induction arrs generalizing acc with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (acc ++ a), Array.size_append]; omega

private theorem array_foldl_append_prefix (arrs : List (Array Block)) (acc : Array Block)
    {i : Nat} (hi : i < acc.size) :
    (arrs.foldl (· ++ ·) acc)[i]? = some (acc[i]'hi) := by
  induction arrs generalizing acc with
  | nil => simp [Array.getElem?_eq_getElem hi]
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have hi' : i < (acc ++ a).size := by rw [Array.size_append]; omega
    rw [ih (acc ++ a) hi']
    congr 1
    exact Array.getElem_append_left hi

theorem placeFunctions_moduleCode_props {fs : List ssa.SsaFunction} {link : Link}
    {pc0 : Nat} {arrs : List (Array Block)} (acc : Array Block)
    (hacc : acc.size = pc0)
    (hmap : (placeFunctions fs pc0).mapM (fun (f, b) => function f b (fun _ => none) link) = some arrs) :
    let code := arrs.foldl (· ++ ·) acc
    code.size = funcsSpan fs pc0 ∧
    (∀ f b, (f, b) ∈ placeFunctions fs pc0 →
      ∃ arr, function f b (fun _ => none) link = some arr ∧
        ∀ off (hoff : off < arr.size), code[b + off]? = some (arr[off]'hoff)) ∧
    (∀ pc, pc0 ≤ pc → pc < code.size →
      ∃ (f : ssa.SsaFunction) (b : Nat) (arr : Array Block) (hbLe : b ≤ pc) (hbLt : pc < b + arr.size),
        (f, b) ∈ placeFunctions fs pc0 ∧
        function f b (fun _ => none) link = some arr ∧
        code[pc]? = some (arr[pc - b]'(by omega))) := by
  induction fs generalizing pc0 arrs acc with
  | nil =>
    cases hmap
    refine ⟨by simpa [funcsSpan] using hacc, fun _ _ hm => by simp [placeFunctions] at hm,
      fun pc hge hlt => by simp [hacc] at hlt; omega⟩
  | cons f rest ih =>
    simp only [placeFunctions, List.mapM_cons] at hmap
    cases hf : function f pc0 (fun _ => none) link with
    | none => simp [hf] at hmap
    | some arr =>
      cases hrest : (placeFunctions rest (blockPc f pc0 f.blocks.val.length)).mapM
          (fun (f, b) => function f b (fun _ => none) link) with
      | none => simp [hf, hrest, Bind.bind, Option.bind] at hmap
      | some restArrs =>
        simp only [hf, hrest, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hmap
        subst arrs
        have harrSize : arr.size = blockPc f 0 f.blocks.val.length := function_size_eq_blockPc0 hf
        have hacc' : (acc ++ arr).size = blockPc f pc0 f.blocks.val.length := by
          rw [Array.size_append, hacc, harrSize, ← blockPc_eq_add_zero_local]
        obtain ⟨hsz, hmem, hdec⟩ := ih (acc ++ arr) hacc' hrest
        refine ⟨by simpa only [List.foldl_cons, funcsSpan] using hsz, ?_, ?_⟩
        · intro g b hgb
          simp only [placeFunctions, List.mem_cons] at hgb
          rcases hgb with hEq | hlater
          · cases hEq
            refine ⟨arr, hf, fun off hoff => ?_⟩
            have hi : pc0 + off < (acc ++ arr).size := by rw [Array.size_append, hacc]; omega
            simp only [List.foldl_cons]
            rw [array_foldl_append_prefix restArrs (acc ++ arr) hi]
            congr 1
            have hge : acc.size ≤ pc0 + off := by omega
            rw [Array.getElem_append_right hge]
            congr 1; omega
          · obtain ⟨arrG, hfG, hplG⟩ := hmem g b hlater
            exact ⟨arrG, hfG, hplG⟩
        · intro pc hge hlt
          by_cases hltF : pc < pc0 + arr.size
          · refine ⟨f, pc0, arr, hge, hltF, List.mem_cons_self .., hf, ?_⟩
            have hi : pc < (acc ++ arr).size := by rw [Array.size_append, hacc]; omega
            simp only [List.foldl_cons]
            rw [array_foldl_append_prefix restArrs (acc ++ arr) hi]
            congr 1
            have hgeA : acc.size ≤ pc := by omega
            rw [Array.getElem_append_right hgeA]
            congr 1; omega
          · have hgeNext : blockPc f pc0 f.blocks.val.length ≤ pc := by
              rw [blockPc_eq_add_zero_local]; omega
            obtain ⟨g, b, arrG, hbLe, hbLt, hmemG, hfG, hcodeAt⟩ := hdec pc hgeNext hlt
            exact ⟨g, b, arrG, hbLe, hbLt, List.mem_cons_of_mem _ hmemG, hfG, hcodeAt⟩

theorem list_filter_set_ne {xs : List ssa.SsaFunction} {i : Nat}
    {before after : ssa.SsaFunction} {m : Nat}
    (hat : xs[i]? = some before) (hmod : after.mod_atom = before.mod_atom)
    (hne : before.mod_atom.val ≠ m) :
    (xs.set i after).filter (fun f => f.mod_atom.val == m) =
      xs.filter (fun f => f.mod_atom.val == m) := by
  induction xs generalizing i with
  | nil => simp at hat
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hat
      subst before
      have h1 : (x.mod_atom.val == m) = false := beq_false_of_ne hne
      have h2 : (after.mod_atom.val == m) = false := by rw [hmod]; exact h1
      simp [List.set_cons_zero, h1, h2]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hat
      simp only [List.set_cons_succ, List.filter_cons]
      rw [ih hat]

theorem list_filter_set_eq {xs : List ssa.SsaFunction} {i : Nat}
    {before after : ssa.SsaFunction}
    (hat : xs[i]? = some before) (hmod : after.mod_atom = before.mod_atom) :
    let m := before.mod_atom.val
    let pre := (xs.take i).filter (fun f => f.mod_atom.val == m)
    let post := (xs.drop (i + 1)).filter (fun f => f.mod_atom.val == m)
    xs.filter (fun f => f.mod_atom.val == m) = pre ++ before :: post ∧
    (xs.set i after).filter (fun f => f.mod_atom.val == m) = pre ++ after :: post := by
  induction xs generalizing i with
  | nil => simp at hat
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hat
      subst before
      have h2 : (after.mod_atom.val == x.mod_atom.val) = true := by rw [hmod]; exact beq_self_eq_true _
      simp [List.set_cons_zero, h2]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hat
      obtain ⟨h1, h2⟩ := ih hat
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.filter_cons]
      split <;> simp [h1, h2]

theorem list_map_mod_atom_set {xs : List ssa.SsaFunction} {i : Nat}
    {before after : ssa.SsaFunction}
    (hat : xs[i]? = some before) (hmod : after.mod_atom = before.mod_atom) :
    (xs.set i after).map (·.mod_atom.val) = xs.map (·.mod_atom.val) := by
  induction xs generalizing i with
  | nil => simp at hat
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hat
      subst before; simp [List.set_cons_zero, hmod]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hat
      simp [List.set_cons_succ, ih hat]

theorem findEntry_append (xs ys : List (ssa.SsaFunction × Nat)) (id : ssa.FuncId) :
    findEntry (xs ++ ys) id = (findEntry xs id).or (findEntry ys id) := by
  unfold findEntry
  induction xs with
  | nil => simp
  | cons p rest ih =>
    simp only [List.cons_append, List.findSome?_cons]
    cases h : (if p.1.id.val = id.val then some p.2 else none) with
    | none => exact ih
    | some v => rfl

theorem findEntry_map_shift (xs : List (ssa.SsaFunction × Nat)) (d : Nat) (id : ssa.FuncId) :
    findEntry (xs.map (fun (f, b) => (f, b + d))) id = (findEntry xs id).map (· + d) := by
  unfold findEntry
  induction xs with
  | nil => rfl
  | cons pair rest ih =>
    cases pair with
    | mk f b =>
      simp only [List.map_cons, List.findSome?_cons]
      by_cases h : f.id.val = id.val
      · simp [h]
      · simp only [h, ↓reduceIte]; exact ih

theorem findEntry_none_of_forall {xs : List (ssa.SsaFunction × Nat)} {id : ssa.FuncId}
    (hall : ∀ p ∈ xs, p.1.id.val ≠ id.val) : findEntry xs id = none := by
  unfold findEntry
  apply List.findSome?_eq_none_iff.mpr
  intro p hp
  simp [hall p hp]

theorem findEntry_some_mem {xs : List (ssa.SsaFunction × Nat)} {id : ssa.FuncId} {pc : Nat}
    (h : findEntry xs id = some pc) :
    ∃ f, (f, pc) ∈ xs ∧ f.id.val = id.val := by
  unfold findEntry at h
  obtain ⟨⟨f, b⟩, hmem, hf⟩ := List.exists_of_findSome?_eq_some h
  by_cases heq : f.id.val = id.val
  · simp only [heq, ↓reduceIte, Option.some.injEq] at hf
    subst hf; exact ⟨f, hmem, heq⟩
  · simp [heq] at hf

theorem placeFunctions_fst_mem {fs : List ssa.SsaFunction} {pc : Nat}
    {f : ssa.SsaFunction} {b : Nat} (h : (f, b) ∈ placeFunctions fs pc) : f ∈ fs := by
  induction fs generalizing pc with
  | nil => simp [placeFunctions] at h
  | cons x rest ih =>
    simp only [placeFunctions, List.mem_cons] at h
    rcases h with hEq | hrest
    · cases hEq; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih hrest)

theorem moduleCode_lookup {p : ssa.SsaProgram} {link : Link}
    {mods : List Nat} {runs : List (Nat × Array Block)}
    (hmap : mods.mapM (moduleCode p link) = some runs)
    (m : Nat) :
    (m ∈ mods → ∃ code, moduleCode p link m = some (m, code) ∧ runs.lookup m = some code) ∧
    (m ∉ mods → runs.lookup m = none) := by
  induction mods generalizing runs with
  | nil =>
    cases hmap
    exact ⟨fun hm => by simp at hm, fun _ => rfl⟩
  | cons a rest ih =>
    simp only [List.mapM_cons] at hmap
    cases ha : moduleCode p link a with
    | none => simp [ha] at hmap
    | some pair =>
      cases hrest : rest.mapM (moduleCode p link) with
      | none => simp [ha, hrest] at hmap
      | some restRuns =>
        simp only [ha, hrest, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hmap
        subst runs
        have hpair1 : pair.1 = a := by
          unfold moduleCode at ha
          cases h1 : (moduleLayout p a).mapM (fun (f, b) => function f b (fun _ => none) link) with
          | none => simp [h1] at ha
          | some ms => simp [h1] at ha; cases ha; rfl
        cases pair with
        | mk k v =>
          dsimp only at hpair1; subst k
          constructor
          · intro hm
            by_cases hma : m = a
            · subst hma; exact ⟨v, ha, by simp [List.lookup]⟩
            · have hm' : m ∈ rest := by
                rcases List.mem_cons.mp hm with rfl | hr
                · exact absurd rfl hma
                · exact hr
              obtain ⟨code, hmc, hlk⟩ := (ih hrest).1 hm'
              exact ⟨code, hmc, by simp [List.lookup, beq_false_of_ne hma, hlk]⟩
          · intro hnot
            have hne : m ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
            have hnot' : m ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
            simp [List.lookup, beq_false_of_ne hne, (ih hrest).2 hnot']

theorem captureCounts_set_lookup_eq {p q : ssa.SsaProgram} {fi : Usize}
    {before after : ssa.SsaFunction}
    (hpAt : p.functions.val[fi.val]? = some before)
    (hqEq : q = { p with functions := p.functions.set fi after })
    (hcapFn : ∀ idx,
      (after.blocks.val.flatMap fun b => b.instrs.val.filterMap fun
        | .MakeFun _ id free => some (id.val, free.val.length) | _ => none).lookup idx =
      (before.blocks.val.flatMap fun b => b.instrs.val.filterMap fun
        | .MakeFun _ id free => some (id.val, free.val.length) | _ => none).lookup idx) :
    ∀ idx, (captureCounts q).lookup idx = (captureCounts p).lookup idx := by
  subst hqEq
  intro idx
  unfold captureCounts
  simp only [alloc.vec.Vec.set_val_eq]
  have hgen : ∀ (xs : List ssa.SsaFunction) (i : Nat),
      xs[i]? = some before →
      ((xs.set i after).flatMap (fun f => f.blocks.val.flatMap fun b => b.instrs.val.filterMap fun
        | .MakeFun _ id free => some (id.val, free.val.length) | _ => none)).lookup idx =
      (xs.flatMap (fun f => f.blocks.val.flatMap fun b => b.instrs.val.filterMap fun
        | .MakeFun _ id free => some (id.val, free.val.length) | _ => none)).lookup idx := by
    intro xs
    induction xs with
    | nil => intro i h; simp at h
    | cons x rest ih =>
      intro i h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst before
        simp only [List.set_cons_zero, List.flatMap_cons, List.lookup_append, hcapFn]
      | succ j =>
        simp only [List.getElem?_cons_succ] at h
        simp only [List.set_cons_succ, List.flatMap_cons, List.lookup_append, ih j h]
  exact hgen p.functions.val fi.val hpAt

theorem blockPc_mono_for_replacement (f : ssa.SsaFunction) (base i j : Nat) (hij : i ≤ j) (hj : j ≤ f.blocks.val.length) :
    blockPc f base i ≤ blockPc f base j := by
  unfold blockPc
  have hsplit : f.blocks.val.take j = f.blocks.val.take i ++ (f.blocks.val.drop i).take (j - i) := by
    have := List.take_add (i := i) (j := j - i) (l := f.blocks.val)
    simpa [Nat.add_sub_of_le hij] using this
  rw [hsplit, List.foldl_append]
  generalize hacc : (f.blocks.val.take i).foldl (fun pc b => pc + b.instrs.val.length + 1) base = acc
  generalize hzs : (f.blocks.val.drop i).take (j - i) = zs
  clear hsplit hacc hzs hij hj
  induction zs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons z rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (by omega) (ih _)

/-- Any function belonging to a program compiled by `CoreToFullSsa.program` has a successful
`CoreToFullSsa.function` translation at its module-local base PC. -/
theorem program_function_some {p : ssa.SsaProgram} {external : Exports} {source : Program}
    {f : ssa.SsaFunction}
    (hprog : program p external = some source)
    (hf : f ∈ p.functions.val) :
    ∃ base arr, function f base (fun _ => none) (programLink p) = some arr := by
  let mods := (p.functions.val.map (·.mod_atom.val)).eraseDups
  change (mods.mapM (moduleCode p (programLink p))).bind _ = some source at hprog
  cases hruns : mods.mapM (moduleCode p (programLink p)) with
  | none => rw [hruns] at hprog; cases hprog
  | some runs =>
    have hmIn : f.mod_atom.val ∈ mods :=
      List.mem_eraseDups.mpr (List.mem_map.mpr ⟨f, hf, rfl⟩)
    obtain ⟨code, hmc, _⟩ := (moduleCode_lookup hruns f.mod_atom.val).1 hmIn
    unfold moduleCode at hmc
    dsimp only at hmc
    cases hmap : (moduleLayout p f.mod_atom.val).mapM
        (fun (g, b) => function g b (fun _ => none) (programLink p)) with
    | none => rw [hmap] at hmc; cases hmc
    | some arrs =>
      have hmemFilt : f ∈ p.functions.val.filter (fun g => g.mod_atom.val == f.mod_atom.val) :=
        List.mem_filter.mpr ⟨hf, beq_self_eq_true _⟩
      have hmemLay : ∃ base, (f, base) ∈ moduleLayout p f.mod_atom.val := by
        unfold moduleLayout
        generalize hfs : p.functions.val.filter (fun g => g.mod_atom.val == f.mod_atom.val) = fs at hmemFilt ⊢
        generalize hpc0 : (0 : Nat) = pc0
        clear hfs hpc0 hmap hmc hruns hprog
        induction fs generalizing pc0 with
        | nil => cases hmemFilt
        | cons g rest ih =>
          rcases List.mem_cons.mp hmemFilt with rfl | hrest
          · exact ⟨pc0, List.mem_cons_self ..⟩
          · obtain ⟨b, hb⟩ := ih hrest _
            exact ⟨b, List.mem_cons_of_mem _ hb⟩
      obtain ⟨base, hbase⟩ := hmemLay
      obtain ⟨arr, hfunc, _⟩ := (placeFunctions_moduleCode_props (acc := #[]) rfl hmap).2.1 f base hbase
      exact ⟨base, arr, hfunc⟩

/-- Any `.MakeFun` instruction inside a program successfully lowered by `CoreToFullSsa.program`
has capture count equal to `(captureCounts p).lookup id.val`. Consequently, any two `.MakeFun`
instructions targeting the same closure `id` in `p` agree on `free.val.length`. -/
protected theorem program_makeFun_consistent {p : ssa.SsaProgram} {external : Exports} {source : Program}
    (hprog : program p external = some source)
    {f1 f2 : ssa.SsaFunction} {b1 b2 : ssa.SsaBlock}
    {d1 d2 : ssa.ValId} {id : ssa.FuncId} {free1 free2 : alloc.vec.Vec ssa.ValId}
    (hf1 : f1 ∈ p.functions.val) (hb1 : b1 ∈ f1.blocks.val) (hi1 : .MakeFun d1 id free1 ∈ b1.instrs.val)
    (hf2 : f2 ∈ p.functions.val) (hb2 : b2 ∈ f2.blocks.val) (hi2 : .MakeFun d2 id free2 ∈ b2.instrs.val) :
    free1.val.length = free2.val.length := by
  have hcap : ∀ {f : ssa.SsaFunction} {b : ssa.SsaBlock} {d : ssa.ValId} {free : alloc.vec.Vec ssa.ValId},
      f ∈ p.functions.val → b ∈ f.blocks.val → .MakeFun d id free ∈ b.instrs.val →
      (captureCounts p).lookup id.val = some free.val.length := by
    intro f b d free hf hb hi
    obtain ⟨base, arr, hfunc⟩ := program_function_some hprog hf
    unfold function at hfunc
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hfunc
    obtain ⟨eb, _, bs, hbs, _⟩ := hfunc
    have hmapMem : ∀ {α β : Type} {g : α → Option β} {xs : List α} {ys : List β} {x : α},
        xs.mapM g = some ys → x ∈ xs → ∃ y, g x = some y := by
      intro α β g xs; induction xs with
      | nil => intro _ _ _ h; cases h
      | cons a rest ih =>
        intro ys x hm hx
        simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
        obtain ⟨y, hy, zs, hzs, _⟩ := hm
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact ⟨y, hy⟩
        · exact ih hzs hrest
    obtain ⟨blkCode, hblk⟩ := hmapMem hbs hb
    unfold block at hblk
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hblk
    obtain ⟨body, hbody, _, _, _⟩ := hblk
    obtain ⟨insCode, hins⟩ := hmapMem hbody hi
    simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff] at hins
    obtain ⟨⟨callee, pc⟩, _, fnEntry, hfnEntry, hif⟩ := hins
    split at hif
    · rename_i hlen
      simp only [programLink, closureEntries, Bind.bind, Option.bind] at hfnEntry
      cases hpf : p.functions.val[id.val]? with
      | none => simp [hpf] at hfnEntry
      | some cf =>
        simp only [hpf] at hfnEntry
        split at hfnEntry
        · cases hfnEntry
        · cases hlk : (captureCounts p).lookup id.val with
          | none => simp [hlk] at hfnEntry
          | some n =>
            simp only [hlk] at hfnEntry
            split at hfnEntry
            · cases hfnEntry
            · cases hc : cf.conv with
              | UnboxedWorker => simp [hc] at hfnEntry
              | Boxed =>
                simp only [hc] at hfnEntry
                cases hfe : findEntry (moduleLayout p callee.mod_atom.val) cf.id with
                | none => simp [hfe] at hfnEntry
                | some _ =>
                  simp only [hfe, Option.pure_def, Option.some.injEq] at hfnEntry
                  subst fnEntry
                  change n = free.val.length at hlen
                  rw [← hlen]
    · cases hif
  have h1 := hcap hf1 hb1 hi1
  have h2 := hcap hf2 hb2 hi2
  exact Option.some.inj (h1.symm.trans h2)

end BeamcProofs.Opt.Extracted.CoreToFullSsa

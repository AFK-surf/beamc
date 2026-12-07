import BeamcProofs.Opt.Extracted.CoreToFullSsaModuleLayout

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Internal
/-- Constructive single-function replacement layout theorem for `CoreToFullSsa.program`,
requiring only `lookup`-equivalence of `MakeFun` capture counts. -/
protected theorem program_replaceFunction_info {p q : ssa.SsaProgram} {fi : Usize}
    {before after : ssa.SsaFunction} {external : Exports} {source target : Program}
    (hpAt : p.functions.val[fi.val]? = some before)
    (hqEq : q = { p with functions := p.functions.set fi after })
    (hid : after.id = before.id)
    (hmod : after.mod_atom = before.mod_atom)
    (hconv : after.conv = before.conv)
    (hpt : after.param_types = before.param_types)
    (hcapEq : ∀ idx, (captureCounts q).lookup idx = (captureCounts p).lookup idx)
    (hids : ∀ (i : Nat) (f : ssa.SsaFunction), p.functions.val[i]? = some f → f.id.val = i)
    (hsrc : program p external = some source)
    (htgt : program q external = some target) :
    Nonempty (ProgramReplaceInfo p q fi before after external source target) := by
  have hbeforeId : before.id.val = fi.val := hids fi.val before hpAt
  have hqAt : q.functions.val[fi.val]? = some after := by
    rw [hqEq]; simp only [alloc.vec.Vec.set_val_eq]
    have hlt := (List.getElem?_eq_some_iff.mp hpAt).1
    rw [List.getElem?_set_self hlt]
  have hqAtNe : ∀ j, j ≠ fi.val → q.functions.val[j]? = p.functions.val[j]? := by
    intro j hj; rw [hqEq]; simp only [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_ne (Ne.symm hj)
  have hqIds : ∀ (i : Nat) (f : ssa.SsaFunction), q.functions.val[i]? = some f → f.id.val = i := by
    intro i f hf
    by_cases hi : i = fi.val
    · subst hi; cases Option.some.inj (hf.symm.trans hqAt); rw [hid, hbeforeId]
    · rw [hqAtNe i hi] at hf; exact hids i f hf
  -- Unpack `program p external = some source` and `program q external = some target`
  let mods := (p.functions.val.map (·.mod_atom.val)).eraseDups
  have hmodsEq : (q.functions.val.map (·.mod_atom.val)).eraseDups = mods := by
    rw [hqEq]; simp only [alloc.vec.Vec.set_val_eq, list_map_mod_atom_set hpAt hmod]; rfl
  unfold program at hsrc htgt
  dsimp only at hsrc htgt
  rw [hmodsEq] at htgt
  change (mods.mapM (moduleCode p (programLink p))).bind _ = some source at hsrc
  change (mods.mapM (moduleCode q (programLink q))).bind _ = some target at htgt
  cases hrunsS : mods.mapM (moduleCode p (programLink p)) with
  | none => rw [hrunsS] at hsrc; cases hsrc
  | some runsS =>
    cases hrunsT : mods.mapM (moduleCode q (programLink q)) with
    | none => rw [hrunsT] at htgt; cases htgt
    | some runsT =>
      rw [hrunsS] at hsrc; rw [hrunsT] at htgt
      simp only [Option.bind_some] at hsrc htgt
      cases Option.some.inj hsrc
      cases Option.some.inj htgt
      -- Split `moduleLayout` of `before.mod_atom.val` into `pre ++ before/after :: post`
      let m0 := before.mod_atom.val
      let pre := (p.functions.val.take fi.val).filter (fun f => f.mod_atom.val == m0)
      let post := (p.functions.val.drop (fi.val + 1)).filter (fun f => f.mod_atom.val == m0)
      obtain ⟨hfiltS, hfiltT⟩ := list_filter_set_eq hpAt hmod
      have hlayS0 : moduleLayout p m0 =
          placeFunctions pre 0 ++ (before, funcsSpan pre 0) ::
            placeFunctions post (blockPc before (funcsSpan pre 0) before.blocks.val.length) := by
        unfold moduleLayout
        rw [hfiltS, placeFunctions_append]; rfl
      have hlayT0 : moduleLayout q m0 =
          placeFunctions pre 0 ++ (after, funcsSpan pre 0) ::
            placeFunctions post (blockPc after (funcsSpan pre 0) after.blocks.val.length) := by
        unfold moduleLayout
        rw [hqEq]; simp only [alloc.vec.Vec.set_val_eq]
        rw [hfiltT, placeFunctions_append]; rfl
      have hlayNe : ∀ m, m ≠ m0 → moduleLayout q m = moduleLayout p m := by
        intro m hne
        unfold moduleLayout
        rw [hqEq]; simp only [alloc.vec.Vec.set_val_eq]
        rw [list_filter_set_ne hpAt hmod (Ne.symm hne)]
      -- Extract `moduleCode` for `m0` in `p` and `q`
      have hm0In : m0 ∈ mods := by
        have hmem : m0 ∈ p.functions.val.map (·.mod_atom.val) :=
          List.mem_map.mpr ⟨before, List.mem_of_getElem? hpAt, rfl⟩
        exact List.mem_eraseDups.mpr hmem
      obtain ⟨codeS0, hmcS0, hlkS0⟩ := (moduleCode_lookup hrunsS m0).1 hm0In
      obtain ⟨codeT0, hmcT0, hlkT0⟩ := (moduleCode_lookup hrunsT m0).1 hm0In
      have hmcArrs : ∀ (prog : ssa.SsaProgram) (m : Nat) (code : Array Block),
          moduleCode prog (programLink prog) m = some (m, code) →
          ∃ arrs, (moduleLayout prog m).mapM (fun (f, b) => function f b (fun _ => none) (programLink prog)) = some arrs ∧
            code = arrs.foldl (· ++ ·) #[] := by
        intro prog m code hmc
        unfold moduleCode at hmc
        cases hm : (moduleLayout prog m).mapM (fun (f, b) => function f b (fun _ => none) (programLink prog)) with
        | none => simp [hm] at hmc
        | some arrs =>
          simp only [hm, Bind.bind, Option.bind, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hmc
          exact ⟨arrs, rfl, hmc.2.symm⟩
      obtain ⟨arrsS0, hmapS0, hcodeS0Eq⟩ := hmcArrs p m0 codeS0 hmcS0
      obtain ⟨arrsT0, hmapT0, hcodeT0Eq⟩ := hmcArrs q m0 codeT0 hmcT0
      let base0 := funcsSpan pre 0
      have hmemBefore : (before, base0) ∈ moduleLayout p m0 := by
        rw [hlayS0]; exact List.mem_append_right _ (List.mem_cons_self ..)
      have hmemAfter : (after, base0) ∈ moduleLayout q m0 := by
        rw [hlayT0]; exact List.mem_append_right _ (List.mem_cons_self ..)
      have hpropsS0 := placeFunctions_moduleCode_props (acc := #[]) rfl hmapS0
      have hpropsT0 := placeFunctions_moduleCode_props (acc := #[]) rfl hmapT0
      obtain ⟨arrS, hfuncS, hplacedS0⟩ := hpropsS0.2.1 before base0 hmemBefore
      obtain ⟨arrT, hfuncT, hplacedT0⟩ := hpropsT0.2.1 after base0 hmemAfter
      have harrSSize : arrS.size = blockPc before 0 before.blocks.val.length := function_size_eq_blockPc0 hfuncS
      have harrTSize : arrT.size = blockPc after 0 after.blocks.val.length := function_size_eq_blockPc0 hfuncT
      have hpostStartS : blockPc before base0 before.blocks.val.length = base0 + arrS.size := by
        rw [blockPc_eq_add_zero_local, harrSSize]
      have hpostStartT : blockPc after base0 after.blocks.val.length = base0 + arrT.size := by
        rw [blockPc_eq_add_zero_local, harrTSize]
      -- Helper: `id` membership in `pre` vs `post` vs `fi`
      have hpreLt : ∀ f ∈ pre, f.id.val < fi.val := by
        intro f hf
        have hfTake := (List.mem_filter.mp hf).1
        obtain ⟨k, hk, hkf⟩ := List.mem_iff_getElem.mp hfTake
        have hkLt : k < fi.val := by
          have := List.length_take_le fi.val p.functions.val; omega
        have hkAt : p.functions.val[k]? = some f := by
          rw [List.getElem?_eq_getElem (Nat.lt_trans hkLt (List.getElem?_eq_some_iff.mp hpAt).1)]
          simpa [List.getElem_take] using congrArg some hkf
        rw [hids k f hkAt]; exact hkLt
      have hpostGt : ∀ f ∈ post, fi.val < f.id.val := by
        intro f hf
        have hfDrop := (List.mem_filter.mp hf).1
        obtain ⟨k, hk, hkf⟩ := List.mem_iff_getElem.mp hfDrop
        have hkAt : p.functions.val[fi.val + 1 + k]? = some f := by
          have hlt : fi.val + 1 + k < p.functions.val.length := by
            simp only [List.length_drop] at hk; omega
          rw [List.getElem?_eq_getElem hlt]
          simpa [List.getElem_drop] using congrArg some hkf
        rw [hids (fi.val + 1 + k) f hkAt]; omega
      -- Core `findEntry` correspondence on `before.mod_atom.val`
      have hfindM0 : ∀ id : ssa.FuncId,
          (id.val = fi.val → findEntry (moduleLayout p before.mod_atom.val) id = some base0 ∧
            findEntry (moduleLayout q before.mod_atom.val) id = some base0) ∧
          (id.val ≠ fi.val →
            (findEntry (moduleLayout p before.mod_atom.val) id = none → findEntry (moduleLayout q before.mod_atom.val) id = none) ∧
            (∀ pcS, findEntry (moduleLayout p before.mod_atom.val) id = some pcS →
              (pcS < base0 ∨ base0 + arrS.size ≤ pcS) ∧
              findEntry (moduleLayout q before.mod_atom.val) id = some
                (if pcS < base0 then pcS else base0 + arrT.size + (pcS - (base0 + arrS.size))))) := by
        intro id
        have hlayS' : moduleLayout p m0 =
            placeFunctions pre 0 ++ (before, base0) ::
              (placeFunctions post 0).map (fun (f, b) => (f, b + (base0 + arrS.size))) := by
          rw [hlayS0, hpostStartS, ← placeFunctions_shift post 0 (base0 + arrS.size), Nat.zero_add]
        have hlayT' : moduleLayout q m0 =
            placeFunctions pre 0 ++ (after, base0) ::
              (placeFunctions post 0).map (fun (f, b) => (f, b + (base0 + arrT.size))) := by
          rw [hlayT0, hpostStartT, ← placeFunctions_shift post 0 (base0 + arrT.size), Nat.zero_add]
        constructor
        · intro hidEq
          have hpreNone : findEntry (placeFunctions pre 0) id = none :=
            findEntry_none_of_forall fun pair hp => by
              have := hpreLt pair.1 (placeFunctions_fst_mem hp); omega
          rw [hlayS', hlayT', findEntry_append, findEntry_append, hpreNone]
          simp [findEntry, hid, hbeforeId, hidEq]
        · intro hidNe
          have hmidS : (if before.id.val = id.val then some base0 else none) = none := by
            simp [hbeforeId, Ne.symm hidNe]
          have hmidT : (if after.id.val = id.val then some base0 else none) = none := by
            simp [hid, hbeforeId, Ne.symm hidNe]
          rw [hlayS', hlayT', findEntry_append, findEntry_append]
          have hconsS : findEntry ((before, base0) :: (placeFunctions post 0).map (fun (f, b) => (f, b + (base0 + arrS.size)))) id =
              (findEntry (placeFunctions post 0) id).map (· + (base0 + arrS.size)) := by
            simp only [findEntry, List.findSome?_cons, hmidS]
            exact findEntry_map_shift (placeFunctions post 0) (base0 + arrS.size) id
          have hconsT : findEntry ((after, base0) :: (placeFunctions post 0).map (fun (f, b) => (f, b + (base0 + arrT.size)))) id =
              (findEntry (placeFunctions post 0) id).map (· + (base0 + arrT.size)) := by
            simp only [findEntry, List.findSome?_cons, hmidT]
            exact findEntry_map_shift (placeFunctions post 0) (base0 + arrT.size) id
          rw [hconsS, hconsT]
          cases hfePre : findEntry (placeFunctions pre 0) id with
          | some pcPre =>
            obtain ⟨fPre, hfPreMem, _⟩ := findEntry_some_mem hfePre
            obtain ⟨_, hpreBound⟩ := placeFunctions_mem_bounds hfPreMem
            -- Every function in `pre` has `blockPc fPre 0 fPre.blocks.val.length ≥ 1` (since `function` succeeded!)
            have hmemM0 : (fPre, pcPre) ∈ moduleLayout p m0 := by
              rw [hlayS0]; exact List.mem_append_left _ hfPreMem
            obtain ⟨arrPre, hfuncPre, _⟩ := hpropsS0.2.1 fPre pcPre hmemM0
            have hposPre : 0 < blockPc fPre 0 fPre.blocks.val.length := by
              unfold function at hfuncPre
              cases hent : fPre.blocks.val.head? with
              | none => rw [hent] at hfuncPre; cases hfuncPre
              | some eb =>
                have hlenPos : 0 < fPre.blocks.val.length := by
                  cases hb : fPre.blocks.val <;> simp [hb] at hent ⊢
                have hgt : 0 < blockPc fPre 0 1 := by
                  cases hb : fPre.blocks.val with
                  | nil => simp [hb] at hlenPos
                  | cons b0 bs => simp [blockPc, hb]
                have hle : blockPc fPre 0 1 ≤ blockPc fPre 0 fPre.blocks.val.length := by
                  have := blockPc_mono_for_replacement fPre 0 1 fPre.blocks.val.length hlenPos (Nat.le_refl _)
                  exact this
                omega
            have hltBase : pcPre < base0 := by omega
            refine ⟨fun h => by simp [Option.or] at h, fun pcS h => ?_⟩
            simp only [Option.or, Option.some.injEq] at h
            subst pcS
            exact ⟨Or.inl hltBase, by simp [Option.or, hltBase]⟩
          | none =>
            simp only [Option.or]
            cases hfePost : findEntry (placeFunctions post 0) id with
            | none => exact ⟨fun _ => rfl, fun _ h => by cases h⟩
            | some pcPost =>
              refine ⟨fun h => (by cases h), fun pcS h => ?_⟩
              simp only [Option.map_some, Option.some.injEq] at h
              subst pcS
              have hnotLt : ¬ (pcPost + (base0 + arrS.size) < base0) := by omega
              refine ⟨Or.inr (by omega), ?_⟩
              simp only [Option.map_some, hnotLt, ↓reduceIte]
              congr 1; omega
      -- Now assemble `ProgramReplaceInfo`!
      refine ⟨{
        baseBefore := base0
        arrS := arrS
        arrT := arrT
        funcS := hfuncS
        funcT := hfuncT
        placedS := fun off hoff => by
          dsimp only; rw [hlkS0, Option.getD_some, hcodeS0Eq]; exact hplacedS0 off hoff
        placedT := fun off hoff => by
          dsimp only; rw [hlkT0, Option.getD_some, hcodeT0Eq]; exact hplacedT0 off hoff
        calleeRel := fun id fS pcS hcS => by
          unfold programLink callee at hcS ⊢
          simp only [Bind.bind, Option.bind] at hcS ⊢
          cases hpf : p.functions.val[id.val]? with
          | none => simp [hpf] at hcS
          | some fn =>
            simp only [hpf] at hcS
            split at hcS
            · cases hcS
            · rename_i hfnId
              cases hfe : findEntry (moduleLayout p fn.mod_atom.val) id with
              | none => simp [hfe] at hcS
              | some pc0 =>
                simp only [hfe, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hcS
                obtain ⟨rfl, rfl⟩ := hcS
                by_cases hfi : id.val = fi.val
                · left
                  have hfnEq : fn = before := Option.some.inj ((hfi ▸ hpf).symm.trans hpAt)
                  subst fn
                  have ⟨hfS, hfT⟩ := (hfindM0 id).1 hfi
                  have hpcEq : pc0 = base0 := Option.some.inj (hfe.symm.trans hfS)
                  subst pc0
                  refine ⟨hfi, rfl, rfl, ?_⟩
                  have hqAt' : q.functions.val[id.val]? = some after := hfi.symm ▸ hqAt
                  rw [hqAt']; simp only [hid, hfnId, ↓reduceIte, hmod, hfT, Option.pure_def]
                · right
                  rw [hqAtNe id.val hfi, hpf]; simp only [hfnId, ↓reduceIte]
                  by_cases hm : fn.mod_atom.val = before.mod_atom.val
                  · rw [hm] at hfe ⊢
                    obtain ⟨hdisj, hfeT⟩ := ((hfindM0 id).2 hfi).2 pc0 hfe
                    exact ⟨hfi, fun _ => hdisj, by rw [hfeT]; simp⟩
                  · rw [hlayNe fn.mod_atom.val hm, hfe]
                    exact ⟨hfi, fun hc => absurd hc hm, by simp [hm]⟩
        calleeNone := fun id hcS => by
          unfold programLink callee at hcS ⊢
          simp only [Bind.bind, Option.bind] at hcS ⊢
          by_cases hfi : id.val = fi.val
          · exfalso
            have hpf := hfi.symm ▸ hpAt
            rw [hpf] at hcS
            have hidEq : ¬ (before.id.val ≠ id.val) := by omega
            simp only [hidEq, ↓reduceIte] at hcS
            rw [(hfindM0 id).1 hfi |>.1] at hcS
            cases hcS
          · rw [hqAtNe id.val hfi]
            cases hpf : p.functions.val[id.val]? with
            | none => rfl
            | some fn =>
              simp only [hpf] at hcS ⊢
              split at hcS
              · rename_i hne; simp [hne]
              · rename_i hne; simp only [hne, ↓reduceIte]
                cases hfe : findEntry (moduleLayout p fn.mod_atom.val) id with
                | some _ => simp [hfe] at hcS
                | none =>
                  by_cases hm : fn.mod_atom.val = m0
                  · rw [hm] at hfe ⊢; rw [((hfindM0 id).2 hfi).1 hfe]
                  · rw [hlayNe fn.mod_atom.val hm, hfe]
        exportIdEq := fun m n a => by
          simp only [programLink, exportId, hqEq]
        literalEq := fun id => by
          simp only [programLink, literalTable, hqEq]
        exportsEqExternal := fun m n a hnone => by
          have hnoneT : (programLink q).exportId m n a = none := by
            simpa [programLink, exportId, hqEq] using hnone
          simp only [hnone, hnoneT, and_self]
        exportsInternal := fun m n a id hsome => by
          have hsomeT : (programLink q).exportId m n a = some id := by
            simpa [programLink, exportId, hqEq] using hsome
          simp only [hsome, hsomeT]
          by_cases hm : m = before.mod_atom.val
          · subst hm
            by_cases hfi : id.val = fi.val
            · obtain ⟨hfS, hfT⟩ := (hfindM0 id).1 hfi
              simp only [hfS, hfT, Option.map_some, Option.getD_some]
              refine ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩, by simp, fun sp hsp => ?_, fun tp htp => ?_⟩
              · cases hsp; exact ⟨base0, rfl, Or.inl ⟨trivial, rfl, rfl, hfi⟩⟩
              · cases htp; exact ⟨base0, rfl⟩
            · obtain ⟨hnoneF, hsomeF⟩ := (hfindM0 id).2 hfi
              cases hfeS : findEntry (moduleLayout p before.mod_atom.val) id with
              | none =>
                rw [hnoneF hfeS]
                simp only [Option.map_none, Option.getD_none]
                exact ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩, trivial, (fun _ h => (by cases h)), (fun _ h => (by cases h))⟩
              | some sp =>
                obtain ⟨hdisj, hfeT⟩ := hsomeF sp hfeS
                rw [hfeT]
                simp only [Option.map_some, Option.getD_some]
                refine ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩, by simp, fun sp' hsp => ?_, fun tp htp => ?_⟩
                · cases hsp
                  exact ⟨_, rfl, Or.inr ⟨fun _ => hdisj, by simp only [↓reduceIte]⟩⟩
                · exact ⟨sp, rfl⟩
          · rw [hlayNe m hm]
            cases hfe : findEntry (moduleLayout p m) id with
            | none =>
              simp only [Option.map_none, Option.getD_none]
              exact ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩, trivial, (fun _ h => (by cases h)), (fun _ h => (by cases h))⟩
            | some sp =>
              simp only [Option.map_some, Option.getD_some]
              refine ⟨⟨fun h => (by cases h), fun h => (by cases h)⟩, by simp, fun sp' hsp => ?_, fun tp htp => ?_⟩
              · cases hsp; exact ⟨sp, rfl, Or.inr ⟨fun hc => absurd hc hm, by simp only [hm, ↓reduceIte]⟩⟩
              · exact ⟨sp, rfl⟩
        funsTables := ⟨rfl, rfl⟩
        funsRelS := fun m idx se hse => by
          dsimp only [programLink, closureEntries] at hse ⊢
          rw [hcapEq idx]
          simp only [Bind.bind, Option.bind] at hse ⊢
          by_cases hfi : idx = fi.val
          · subst hfi
            rw [hpAt] at hse; rw [hqAt]
            simp only [hid, hmod, hpt, hconv] at hse ⊢
            split at hse
            · cases hse
            · rename_i hne; simp only [hne, ↓reduceIte]
              cases hlk : (captureCounts p).lookup fi.val with
              | none => simp [hlk] at hse
              | some n =>
                simp only [hlk] at hse ⊢
                split at hse
                · cases hse
                · rename_i hle; simp only [hle, ↓reduceIte]
                  cases hc : before.conv with
                  | UnboxedWorker => simp [hc] at hse
                  | Boxed =>
                    simp only [hc] at hse ⊢
                    have hmEq : m = before.mod_atom.val := by
                      have : ¬ (before.id.val ≠ fi.val ∨ before.mod_atom.val ≠ m) := hne
                      omega
                    subst hmEq
                    obtain ⟨hfS, hfT⟩ := (hfindM0 before.id).1 hbeforeId
                    rw [hfS] at hse; rw [hfT]
                    simp only [Option.pure_def, Option.some.injEq] at hse
                    subst se
                    exact ⟨_, rfl, rfl, Or.inl ⟨by simp, rfl, rfl, by simp, by dsimp only; omega⟩⟩
          · rw [hqAtNe idx hfi]
            cases hpf : p.functions.val[idx]? with
            | none => simp [hpf] at hse
            | some fn =>
              simp only [hpf] at hse ⊢
              split at hse
              · cases hse
              · rename_i hne; simp only [hne, ↓reduceIte]
                cases hlk : (captureCounts p).lookup idx with
                | none => simp [hlk] at hse
                | some n =>
                  simp only [hlk] at hse ⊢
                  split at hse
                  · cases hse
                  · rename_i hle; simp only [hle, ↓reduceIte]
                    cases hc : fn.conv with
                    | UnboxedWorker => simp [hc] at hse
                    | Boxed =>
                      simp only [hc] at hse ⊢
                      cases hfeS : findEntry (moduleLayout p m) fn.id with
                      | none => simp [hfeS] at hse
                      | some pcS =>
                        simp only [hfeS, Option.pure_def, Option.some.injEq] at hse
                        subst se
                        by_cases hm : m = before.mod_atom.val
                        · subst hm
                          have hfnIdNe : fn.id.val ≠ fi.val := by rw [hids idx fn hpf]; exact hfi
                          obtain ⟨hdisj, hfeT⟩ := ((hfindM0 fn.id).2 hfnIdNe).2 pcS hfeS
                          rw [hfeT]
                          exact ⟨_, rfl, rfl, Or.inr ⟨fun _ => hdisj, by simp only [↓reduceIte]⟩⟩
                        · rw [hlayNe m hm, hfeS]
                          exact ⟨_, rfl, rfl, Or.inr ⟨fun hc => absurd hc hm, by simp only [hm, ↓reduceIte]⟩⟩
        funsRelT := fun m idx te hte => by
          dsimp only [programLink, closureEntries] at hte ⊢
          rw [hcapEq idx] at hte
          simp only [Bind.bind, Option.bind] at hte ⊢
          by_cases hfi : idx = fi.val
          · subst hfi
            rw [hqAt] at hte; rw [hpAt]
            simp only [hid, hmod, hpt, hconv] at hte ⊢
            split at hte
            · cases hte
            · rename_i hne; simp only [hne, ↓reduceIte]
              cases hlk : (captureCounts p).lookup fi.val with
              | none => simp [hlk] at hte
              | some n =>
                simp only [hlk] at hte ⊢
                split at hte
                · cases hte
                · rename_i hle; simp only [hle, ↓reduceIte]
                  cases hc : before.conv with
                  | UnboxedWorker => simp [hc] at hte
                  | Boxed =>
                    simp only [hc] at hte ⊢
                    have hmEq : m = before.mod_atom.val := by
                      have : ¬ (before.id.val ≠ fi.val ∨ before.mod_atom.val ≠ m) := hne
                      omega
                    subst hmEq
                    obtain ⟨hfS, hfT⟩ := (hfindM0 before.id).1 hbeforeId
                    rw [hfT] at hte; rw [hfS]
                    simp only [Option.pure_def, Option.some.injEq] at hte
                    subst te
                    exact ⟨_, rfl, rfl, Or.inl ⟨by simp, rfl, rfl, by simp, by dsimp only; omega⟩⟩
          · rw [hqAtNe idx hfi] at hte
            cases hpf : p.functions.val[idx]? with
            | none => simp [hpf] at hte
            | some fn =>
              simp only [hpf] at hte ⊢
              split at hte
              · cases hte
              · rename_i hne; simp only [hne, ↓reduceIte]
                cases hlk : (captureCounts p).lookup idx with
                | none => simp [hlk] at hte
                | some n =>
                  simp only [hlk] at hte ⊢
                  split at hte
                  · cases hte
                  · rename_i hle; simp only [hle, ↓reduceIte]
                    cases hc : fn.conv with
                    | UnboxedWorker => simp [hc] at hte
                    | Boxed =>
                      simp only [hc] at hte ⊢
                      by_cases hm : m = before.mod_atom.val
                      · subst hm
                        have hfnIdNe : fn.id.val ≠ fi.val := by rw [hids idx fn hpf]; exact hfi
                        cases hfeS : findEntry (moduleLayout p before.mod_atom.val) fn.id with
                        | none =>
                          rw [((hfindM0 fn.id).2 hfnIdNe).1 hfeS] at hte; cases hte
                        | some pcS =>
                          obtain ⟨hdisj, hfeT⟩ := ((hfindM0 fn.id).2 hfnIdNe).2 pcS hfeS
                          rw [hfeT] at hte
                          simp only [Option.pure_def, Option.some.injEq] at hte
                          subst te
                          exact ⟨_, rfl, rfl, Or.inr ⟨fun _ => hdisj, by simp only [↓reduceIte]⟩⟩
                      · rw [hlayNe m hm] at hte
                        cases hfeS : findEntry (moduleLayout p m) fn.id with
                        | none => simp [hfeS] at hte
                        | some pcS =>
                          simp only [hfeS, Option.pure_def, Option.some.injEq] at hte
                          subst te
                          exact ⟨_, rfl, rfl, Or.inr ⟨fun hc => absurd hc hm, by simp only [hm, ↓reduceIte]⟩⟩
        extBlockAt := fun m pcS pcT hout hpcT => by
          dsimp only
          by_cases hmIn : m ∈ mods
          · obtain ⟨codeS, hmcS, hlkS⟩ := (moduleCode_lookup hrunsS m).1 hmIn
            obtain ⟨codeT, hmcT, hlkT⟩ := (moduleCode_lookup hrunsT m).1 hmIn
            rw [hlkS, hlkT, Option.getD_some, Option.getD_some]
            by_cases hltT : pcT < codeT.size
            · right
              obtain ⟨arrsS, hmapS, hcodeSEq⟩ := hmcArrs p m codeS hmcS
              obtain ⟨arrsT, hmapT, hcodeTEq⟩ := hmcArrs q m codeT hmcT
              subst codeS; subst codeT
              have hpropsS := placeFunctions_moduleCode_props (acc := #[]) rfl hmapS
              have hpropsT := placeFunctions_moduleCode_props (acc := #[]) rfl hmapT
              obtain ⟨g, baseT, arrGT, hbTLe, hbTLt, hmemT, hfuncGT, hcodeTAt⟩ :=
                hpropsT.2.2 pcT (Nat.zero_le _) hltT
              have harrGTSize : arrGT.size = blockPc g 0 g.blocks.val.length := function_size_eq_blockPc0 hfuncGT
              by_cases hm0 : m = before.mod_atom.val
              · subst hm0
                change (g, baseT) ∈ moduleLayout q m0 at hmemT
                rw [hlayT0] at hmemT
                rcases List.mem_append.mp hmemT with hpreMem | hconsMem
                · -- `g` is in `pre`!
                  obtain ⟨_, hpreBnd⟩ := placeFunctions_mem_bounds hpreMem
                  have hltBase : baseT + arrGT.size ≤ base0 := by omega
                  have hpcSLt : pcS < base0 := by
                    simp only [↓reduceIte] at hpcT
                    split at hpcT <;> omega
                  have hpcEq : pcT = pcS := by simp [hpcSLt] at hpcT; exact hpcT
                  have hmemS : (g, baseT) ∈ moduleLayout p m0 := by
                    rw [hlayS0]; exact List.mem_append_left _ hpreMem
                  obtain ⟨arrGS, hfuncGS, hplGS⟩ := hpropsS.2.1 g baseT hmemS
                  have harrGSSize : arrGS.size = arrGT.size := by
                    rw [function_size_eq_blockPc0 hfuncGS, harrGTSize]
                  have hgMod : g.mod_atom.val = m0 :=
                    beq_iff_eq.mp (List.mem_filter.mp (placeFunctions_fst_mem hpreMem)).2
                  refine ⟨g, baseT, baseT, pcT - baseT, arrGS, arrGT, by omega, harrGSSize, hgMod,
                    by omega, by omega, fun _ _ => by omega,
                    fun _ hnot => absurd (by omega) hnot, by simp [show baseT < base0 by omega],
                    hfuncGS, hfuncGT, ?_, hcodeTAt⟩
                  have h1 := hplGS (pcT - baseT) (by omega)
                  simpa [show baseT + (pcT - baseT) = pcS by omega] using h1
                · rcases List.mem_cons.mp hconsMem with hEq | hpostMem
                  · cases hEq
                    -- Impossible: `pcT` is in `[base0, base0 + arrT.size)`, contradicting `hout` + `hpcT`!
                    exfalso
                    simp only [↓reduceIte] at hpcT
                    rcases hout rfl with hlt | hge
                    · simp only [hlt, ↓reduceIte] at hpcT; omega
                    · have hnlt : ¬ pcS < base0 := by omega
                      simp only [hnlt, ↓reduceIte] at hpcT; omega
                  · -- `g` is in `post`!
                    change (g, baseT) ∈ placeFunctions post (blockPc after base0 after.blocks.val.length) at hpostMem
                    rw [hpostStartT, ← Nat.zero_add (base0 + arrT.size), placeFunctions_shift post 0 (base0 + arrT.size)] at hpostMem
                    obtain ⟨⟨g0, b0⟩, hb0Mem, hpairEq⟩ := List.mem_map.mp hpostMem
                    cases hpairEq
                    have hmemS : (g, b0 + (base0 + arrS.size)) ∈ moduleLayout p m0 := by
                      rw [hlayS0]
                      change _ ∈ placeFunctions pre 0 ++ (before, base0) :: placeFunctions post (blockPc before base0 before.blocks.val.length)
                      rw [hpostStartS, ← Nat.zero_add (base0 + arrS.size), placeFunctions_shift post 0 (base0 + arrS.size)]
                      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(g, b0), hb0Mem, by simp⟩))
                    obtain ⟨arrGS, hfuncGS, hplGS⟩ := hpropsS.2.1 g (b0 + (base0 + arrS.size)) hmemS
                    have harrGSSize : arrGS.size = arrGT.size := by
                      rw [function_size_eq_blockPc0 hfuncGS, harrGTSize]
                    have hgMod : g.mod_atom.val = m0 :=
                      beq_iff_eq.mp (List.mem_filter.mp (placeFunctions_fst_mem hb0Mem)).2
                    have hnotLt : ¬ pcS < base0 := by
                      intro hlt; simp only [hlt, ↓reduceIte] at hpcT; omega
                    simp only [hnotLt, ↓reduceIte] at hpcT
                    have hbaseSNlt : ¬ (b0 + (base0 + arrS.size) < base0) := by omega
                    refine ⟨g, b0 + (base0 + arrS.size), b0 + (base0 + arrT.size),
                      pcT - (b0 + (base0 + arrT.size)), arrGS, arrGT, by omega, harrGSSize, hgMod,
                      by omega, by omega, fun _ hlt => absurd hlt hbaseSNlt,
                      fun _ _ => by omega, by simp [hbaseSNlt]; omega,
                      hfuncGS, hfuncGT, ?_, hcodeTAt⟩
                    have h1 := hplGS (pcT - (b0 + (base0 + arrT.size))) (by omega)
                    simpa [show b0 + (base0 + arrS.size) + (pcT - (b0 + (base0 + arrT.size))) = pcS by omega] using h1
              · -- `m ≠ before.mod_atom.val`: identical `moduleLayout`!
                have hpcEq : pcT = pcS := by simp only [hm0, ↓reduceIte] at hpcT; exact hpcT
                have hmemS : (g, baseT) ∈ moduleLayout p m := by rw [← hlayNe m hm0]; exact hmemT
                obtain ⟨arrGS, hfuncGS, hplGS⟩ := hpropsS.2.1 g baseT hmemS
                have harrGSSize : arrGS.size = arrGT.size := by
                  rw [function_size_eq_blockPc0 hfuncGS, harrGTSize]
                have hgMod : g.mod_atom.val = m :=
                  beq_iff_eq.mp (List.mem_filter.mp (placeFunctions_fst_mem hmemS)).2
                refine ⟨g, baseT, baseT, pcT - baseT, arrGS, arrGT, by omega, harrGSSize, hgMod,
                  by omega, by omega, fun hc => absurd hc hm0,
                  fun hc => absurd hc hm0, by simp only [hm0, ↓reduceIte],
                  hfuncGS, hfuncGT, ?_, hcodeTAt⟩
                have h1 := hplGS (pcT - baseT) (by omega)
                simpa [show baseT + (pcT - baseT) = pcS by omega] using h1
            · left
              refine ⟨?_, Array.getElem?_eq_none (Nat.not_lt.mp hltT)⟩
              apply Array.getElem?_eq_none
              obtain ⟨arrsS, hmapS, hcodeSEq⟩ := hmcArrs p m codeS hmcS
              obtain ⟨arrsT, hmapT, hcodeTEq⟩ := hmcArrs q m codeT hmcT
              subst codeS; subst codeT
              have hszS := (placeFunctions_moduleCode_props (acc := #[]) rfl hmapS).1
              have hszT := (placeFunctions_moduleCode_props (acc := #[]) rfl hmapT).1
              simp only [Array.size_empty] at hszS hszT
              by_cases hm0 : m = before.mod_atom.val
              · subst hm0
                change (arrsS.foldl (· ++ ·) #[]).size = funcsSpan (p.functions.val.filter (fun f => f.mod_atom.val == m0)) 0 at hszS
                rw [hfiltS] at hszS
                have hfiltTq : q.functions.val.filter (fun f => f.mod_atom.val == m0) = pre ++ after :: post := by
                  rw [hqEq]; simp only [alloc.vec.Vec.set_val_eq]; exact hfiltT
                change (arrsT.foldl (· ++ ·) #[]).size = funcsSpan (q.functions.val.filter (fun f => f.mod_atom.val == m0)) 0 at hszT
                rw [hfiltTq] at hszT
                have hspS : funcsSpan (pre ++ before :: post) 0 = funcsSpan post 0 + (base0 + arrS.size) := by
                  simp only [funcsSpan, List.foldl_append, List.foldl_cons]
                  change funcsSpan post (blockPc before base0 before.blocks.val.length) = _
                  rw [hpostStartS]
                  simpa [funcsSpan] using funcsSpan_add post 0 (base0 + arrS.size)
                have hspT : funcsSpan (pre ++ after :: post) 0 = funcsSpan post 0 + (base0 + arrT.size) := by
                  simp only [funcsSpan, List.foldl_append, List.foldl_cons]
                  change funcsSpan post (blockPc after base0 after.blocks.val.length) = _
                  rw [hpostStartT]
                  simpa [funcsSpan] using funcsSpan_add post 0 (base0 + arrT.size)
                rw [hspS] at hszS; rw [hspT] at hszT
                simp only [↓reduceIte] at hpcT
                rcases hout rfl with hlt | hge
                · simp only [hlt, ↓reduceIte] at hpcT; omega
                · have hnlt : ¬ pcS < base0 := by omega
                  simp only [hnlt, ↓reduceIte] at hpcT; omega
              · have hfiltEq : q.functions.val.filter (fun f => f.mod_atom.val == m) =
                    p.functions.val.filter (fun f => f.mod_atom.val == m) := by
                  rw [hqEq]; simp only [alloc.vec.Vec.set_val_eq]
                  exact list_filter_set_ne hpAt hmod (Ne.symm hm0)
                rw [hfiltEq] at hszT
                simp only [hm0, ↓reduceIte] at hpcT
                omega
          · left
            rw [(moduleCode_lookup hrunsS m).2 hmIn, (moduleCode_lookup hrunsT m).2 hmIn, Option.getD_none]
            simp
      }⟩

end BeamcProofs.Opt.Extracted.CoreToFullSsa

import BeamcProofs.Opt.Preserve.DceShape
import BeamcProofs.Ssa.VerifyWF
/-
  DCE keeps the verifier's structural facts (`StructOK`): the header, the mid-block edges
  into parameterless blocks, and terminator edges whose arguments match their target's
  parameters (DCE drops a dead parameter together with the matching argument of every
  incoming arm).
-/

namespace BeamcProofs.Opt.Preserve

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Ssa
open BeamcProofs.Opt.FullPassSound.Dce
open BeamcProofs.Opt.Extracted.InstDce (selectArguments)

theorem selectArguments_cons' (args : List ssa.ValId) (keep : List Bool)
    (arg : ssa.ValId) (head : Bool) (n : Nat) :
    selectArguments (arg :: args) (head :: keep) (n + 1) =
      (if head then [arg] else []) ++ selectArguments args keep n := by
  unfold selectArguments
  rw [List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
  cases head <;> simp

/-- Filtering arguments by their parameters' liveness keeps the parameter/argument pairs. -/
theorem select_zip (live : opt.util.BitSet) :
    ∀ (params args : List ssa.ValId), params.length = args.length →
      (params.filter (fun id => bmem live id.val)).zip
          (selectArguments args (params.map (fun id => bmem live id.val)) args.length) =
        (params.zip args).filter (fun pair => bmem live pair.1.val)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | param :: rest, arg :: tail, h => by
    have h' : rest.length = tail.length := by simpa using h
    simp only [List.length_cons, List.map_cons, selectArguments_cons', List.zip_cons_cons]
    cases marked : bmem live param.val <;> simp [marked, select_zip live rest tail h']

theorem select_length (live : opt.util.BitSet) :
    ∀ (params args : List ssa.ValId), params.length = args.length →
      (selectArguments args (params.map (fun id => bmem live id.val)) args.length).length =
        (params.filter (fun id => bmem live id.val)).length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | param :: rest, arg :: tail, h => by
    have h' : rest.length = tail.length := by simpa using h
    simp only [List.length_cons, List.map_cons, selectArguments_cons']
    cases marked : bmem live param.val <;> simp [marked, select_length live rest tail h']

/-- An edge stays well-formed when DCE filters the target's parameters and the edge's
arguments with the same liveness mask. -/
theorem edgeOK_filter {f g : ssa.SsaFunction} (live : opt.util.BitSet)
    (types : g.val_types = f.val_types) (hlen : g.blocks.val.length = f.blocks.val.length)
    {t : ssa.BlockId} {args args' : List ssa.ValId}
    (params : ∀ (hf : t.val < f.blocks.val.length) (hg : t.val < g.blocks.val.length),
      g.blocks.val[t.val].params.val = if t.val = 0 then f.blocks.val[t.val].params.val
        else f.blocks.val[t.val].params.val.filter (fun id => bmem live id.val))
    (hargs : ∀ (hf : t.val < f.blocks.val.length), args' =
      if t.val ≠ 0 ∧ f.blocks.val[t.val].params.val.any (fun id => !bmem live id.val) = true
      then selectArguments args (f.blocks.val[t.val].params.val.map (fun id => bmem live id.val))
        args.length
      else args)
    (h : BeamcProofs.Ssa.EdgeOK f t args) : BeamcProofs.Ssa.EdgeOK g t args' := by
  obtain ⟨ht, hl, hty⟩ := h
  have htg : t.val < g.blocks.val.length := hlen ▸ ht
  have hp := params ht htg
  have ha := hargs ht
  -- the pairs (parameter, argument) of the new edge are among the old ones
  suffices key : g.blocks.val[t.val].params.val.length = args'.length ∧
      (g.blocks.val[t.val].params.val.zip args').Sublist (f.blocks.val[t.val].params.val.zip args) by
    refine ⟨htg, key.1, fun k hk hk' => ?_⟩
    have hmem : (g.blocks.val[t.val].params.val[k], args'[k]) ∈
        g.blocks.val[t.val].params.val.zip args' := by
      rw [List.mem_iff_getElem]
      exact ⟨k, by simp; omega, by simp⟩
    obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp (key.2.subset hmem)
    simp only [List.getElem_zip, Prod.mk.injEq] at hjv
    have hj1 : j < args.length := by simp at hj; omega
    have hj2 : j < f.blocks.val[t.val].params.val.length := by simp at hj; omega
    obtain ⟨h1, h2, he⟩ := hty j hj1 hj2
    rw [← hjv.1, ← hjv.2]
    refine ⟨by rw [types]; exact h1, by rw [types]; exact h2, ?_⟩
    simp only [types]; exact he
  by_cases t0 : t.val = 0
  · rw [hp, if_pos t0]
    rw [ha, if_neg (by simp [t0])]
    exact ⟨hl, List.Sublist.refl _⟩
  · rw [hp, if_neg t0]
    by_cases dead : f.blocks.val[t.val].params.val.any (fun id => !bmem live id.val) = true
    · rw [ha, if_pos ⟨t0, dead⟩]
      have z := select_zip live f.blocks.val[t.val].params.val args hl
      exact ⟨(select_length live _ args hl).symm, by rw [z]; exact List.filter_sublist⟩
    · rw [ha, if_neg (fun c => dead c.2)]
      have all : f.blocks.val[t.val].params.val.filter (fun id => bmem live id.val) =
          f.blocks.val[t.val].params.val := by
        rw [List.filter_eq_self]
        intro x hx
        by_contra hn
        exact dead (List.any_eq_true.mpr ⟨x, hx, by simpa using hn⟩)
      rw [all]
      exact ⟨hl, List.Sublist.refl _⟩

theorem dce_header_fields {f g : ssa.SsaFunction} (sel : Selection f g) : g.val_types = f.val_types ∧ g.arity = f.arity ∧
    g.param_types = f.param_types := by
  have h := sel.header
  refine ⟨?_, ?_, ?_⟩ <;> (rw [h])

theorem dce_ids {f g : ssa.SsaFunction} (sel : Selection f g) (i : Nat) (hf : i < f.blocks.val.length) (hg : i < g.blocks.val.length) :
    g.blocks.val[i].id = f.blocks.val[i].id := by
  have rows := (Extracted.InstDce.parameter_rewrite_layout sel.parameters).1
  have rows' : g.blocks.val.map (fun b => (b.id, b.instrs)) =
      sel.swept.val.map (fun b => (b.id, b.instrs)) := rows
  obtain ⟨sw, swAt, same, _⟩ := (Extracted.InstDce.sweep_blocks sel.instructions).2 i
    f.blocks.val[i] (List.getElem?_eq_getElem hf)
  have e1 := congrArg (fun l => (l[i]?).map Prod.fst) rows'
  simp only [List.getElem?_map, List.getElem?_eq_getElem hg, swAt, Option.map_some,
    Option.some.injEq] at e1
  rw [e1, same]

theorem dce_params {f g : ssa.SsaFunction} (sel : Selection f g) (i : Nat) (hf : i < f.blocks.val.length) (hg : i < g.blocks.val.length) :
    g.blocks.val[i].params.val = if i = 0 then f.blocks.val[i].params.val
      else f.blocks.val[i].params.val.filter (fun id => bmem sel.live id.val) := by
  obtain ⟨next, nextAt, _, params⟩ := sel.row (List.getElem?_eq_getElem hf)
  rw [List.getElem?_eq_getElem hg] at nextAt
  rw [Option.some.inj nextAt, params]

theorem dce_instrs {f g : ssa.SsaFunction} (sel : Selection f g) (i : Nat) (hf : i < f.blocks.val.length) (hg : i < g.blocks.val.length) :
    g.blocks.val[i].instrs.val =
      Extracted.InstDce.requiredInstructions f.val_types.deref sel.live f.blocks.val[i].instrs.val := by
  obtain ⟨next, nextAt, instrs, _⟩ := sel.row (List.getElem?_eq_getElem hf)
  rw [List.getElem?_eq_getElem hg] at nextAt
  rw [Option.some.inj nextAt, instrs]

/-- One normal arm of block `b` (a `Switch` case or default included), as DCE's parameter
sweep sees it. -/
theorem dce_arm {f g : ssa.SsaFunction} (sel : Selection f g)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    {b : Nat} (hb : b < f.blocks.val.length) {arm : U32} {t : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} (listed : (arm, t, args) ∈ referenceArmsAll f.blocks.val[b].term)
    (ht : t.val < f.blocks.val.length) :
    argumentsAllAt g.blocks b arm =
      if t.val ≠ 0 ∧ f.blocks.val[t.val].params.val.any (fun id => !bmem sel.live id.val) = true
      then filteredAt sel.live f.blocks.val[t.val].params.val (some args.val)
      else some args.val := by
  have src : argumentsAllAt f.blocks b arm = some args.val := by
    simp only [argumentsAllAt, List.getElem?_eq_getElem hb, Option.bind_some]
    exact reference_arm_arguments_all listed
  have q := (parameter_sweep_all sel fit).2
    ⟨b, f.blocks.val[b], List.getElem?_eq_getElem hb, arm, t, args, listed, f.blocks.val[t.val],
      List.getElem?_eq_getElem ht⟩
  simpa only [src] using q

theorem dce_edge {f g : ssa.SsaFunction} (sel : Selection f g)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    {b : Nat} (hb : b < f.blocks.val.length) {arm : U32} {t : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} {args' : List ssa.ValId}
    (listed : (arm, t, args) ∈ referenceArmsAll f.blocks.val[b].term)
    (after : argumentsAllAt g.blocks b arm = some args')
    (h : BeamcProofs.Ssa.EdgeOK f t args.val) : BeamcProofs.Ssa.EdgeOK g t args' := by
  obtain ⟨hlen, _⟩ := dce_skeleton sel fit
  have ht := h.1
  have harm := dce_arm sel fit hb listed ht
  rw [after] at harm
  refine edgeOK_filter sel.live (dce_header_fields sel).1 hlen
    (fun hf hg => dce_params sel t.val hf hg) (fun _ => ?_) h
  split at harm
  · rename_i c
    rw [if_pos c]
    simp only [filteredAt, Option.map_some, Option.some.injEq] at harm
    exact harm
  · rename_i c
    rw [if_neg c]
    exact Option.some.inj harm

theorem dce_term {f g : ssa.SsaFunction} (sel : Selection f g)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    {b : Nat} (hb : b < f.blocks.val.length) (hbg : b < g.blocks.val.length)
    (h : BeamcProofs.Ssa.TermOK f f.blocks.val[b].term) :
    BeamcProofs.Ssa.TermOK g g.blocks.val[b].term := by
  have shapes := (parameter_sweep_all sel fit).1
  have hshape := congrArg (fun l => l[b]?) shapes
  simp only [shapesAll, List.getElem?_map, List.getElem?_eq_getElem hb,
    List.getElem?_eq_getElem hbg, Option.map_some, Option.some.injEq, Function.comp] at hshape
  have types := (dce_header_fields sel).1
  obtain ⟨arms, ran⟩ := in_edges_term_arms fit sel.incoming _ (List.getElem_mem hb)
  have edge := fun {arm t args args'} listed after h =>
    dce_edge sel fit (b := b) hb (arm := arm) (t := t) (args := args) (args' := args')
      listed after h
  have argsG : ∀ arm, argumentsAllAt g.blocks b arm = armArgumentsAll g.blocks.val[b].term arm := by
    intro arm; simp [argumentsAllAt, List.getElem?_eq_getElem hbg]
  generalize f.blocks.val[b].term = tf at h hshape edge ran
  generalize g.blocks.val[b].term = tg at hshape argsG ⊢
  have ne : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by
    unfold opt.ir.ARM_ELSE opt.ir.ARM_THEN ssa.TERM_ARM_ELSE ssa.TERM_ARM_THEN; decide
  cases tf <;> cases tg <;> (try simp only [termShapeAll, reduceCtorEq] at hshape) <;>
    (try simp only [BeamcProofs.Ssa.TermOK] at h ⊢)
  case Switch.Switch v k cs d da v' k' cs' d' da' =>
    rw [ssa.SsaTerm.Switch.injEq] at hshape
    obtain ⟨rfl, rfl, hcs, rfl, -⟩ := hshape
    have hcs' : cs'.val.map eraseCase = cs.val.map eraseCase := by
      have := congrArg alloc.vec.Vec.val hcs
      rwa [alloc.vec.Vec.from_val, alloc.vec.Vec.from_val] at this
    have hlen : cs'.val.length = cs.val.length := by
      simpa using congrArg List.length hcs'
    have fits := switch_arms_fit ran
    have fits' : cs'.val.length + 4 ≤ 2 ^ 32 := hlen ▸ fits
    obtain ⟨hcases, hdef⟩ := h
    refine ⟨fun c hc => ?_, ?_⟩
    · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hc
      have hi : i < cs.val.length := hlen ▸ hi'
      have tgt : cs'.val[i].target = cs.val[i].target := by
        have := congrArg (fun l => l[i]?) hcs'
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
          Option.map_some, Option.some.injEq] at this
        have e := congrArg ssa.SwitchCase.target this
        exact e
      rw [tgt]
      exact edge (switch_case_listed fits hi)
        (by rw [argsG]; exact reference_arm_arguments_all (switch_case_listed fits' hi'))
        (hcases _ (List.getElem_mem hi))
    · exact edge (switch_default_listed fits)
        (by rw [argsG]; exact reference_arm_arguments_all (switch_default_listed fits'))
        hdef
  all_goals first
    | trivial
    | (obtain ⟨rfl, -⟩ := Prod.mk.inj hshape
       exact @edge opt.ir.ARM_JUMP _ _ _ (by simp [referenceArmsAll]) (by rw [argsG]; simp [armArgumentsAll]) h)
    | (simp only [ssa.SsaTerm.Jump.injEq] at hshape
       obtain ⟨rfl, -⟩ := hshape
       exact @edge opt.ir.ARM_JUMP _ _ _ (by simp [referenceArmsAll]) (by rw [argsG]; simp [armArgumentsAll]) h)
    | (simp only [ssa.SsaTerm.Branch.injEq] at hshape
       obtain ⟨rfl, rfl, -, rfl, -⟩ := hshape
       exact ⟨by rw [types]; exact h.1,
         @edge opt.ir.ARM_THEN _ _ _ (by simp [referenceArmsAll]) (by rw [argsG]; simp [armArgumentsAll]) h.2.1,
         @edge opt.ir.ARM_ELSE _ _ _ (by simp [referenceArmsAll]) (by rw [argsG]; simp [armArgumentsAll, ne]) h.2.2⟩)

/-- DCE keeps the verifier's structural facts. -/
theorem dce_struct {f g : ssa.SsaFunction} (sel : Selection f g)
    (fit : f.blocks.val.length ≤ 2 ^ 32)
    (h : BeamcProofs.Ssa.StructOK f) : BeamcProofs.Ssa.StructOK g := by
  obtain ⟨hlen, _⟩ := dce_skeleton sel fit
  obtain ⟨types, arity, ptypes⟩ := dce_header_fields sel
  obtain ⟨⟨h0, hids, hel, hpl, hety⟩, hblocks⟩ := h
  have h0g : 0 < g.blocks.val.length := hlen ▸ h0
  have hp0 : g.blocks.val[0].params.val = f.blocks.val[0].params.val := by
    simpa using dce_params sel 0 h0 h0g
  refine ⟨⟨h0g, fun b hb => ?_, ?_, ?_, fun k hk hk' => ?_⟩, fun b hb => ⟨?_, fun i hi => ?_⟩⟩
  · rw [dce_ids sel b (hlen ▸ hb) hb]; exact hids b _
  · rw [hp0, arity]; exact hel
  · rw [ptypes, arity]; exact hpl
  · have hk2 : k < f.blocks.val[0].params.val.length := by rwa [hp0] at hk
    have e : g.blocks.val[0].params.val[k] = f.blocks.val[0].params.val[k] :=
      List.getElem_of_eq hp0 hk
    obtain ⟨hv, he⟩ := hety k hk2 (by rwa [ptypes] at hk')
    refine ⟨by rw [e, types]; exact hv, ?_⟩
    simp only [e, types, ptypes]
    exact he
  · exact dce_term sel fit (hlen ▸ hb) hb (hblocks b (hlen ▸ hb)).1
  · intro t ht
    have hbf : b < f.blocks.val.length := hlen ▸ hb
    have key : ∀ x ∈ g.blocks.val[b].instrs.val, x ∈ f.blocks.val[b].instrs.val := by
      rw [dce_instrs sel b hbf hb]
      intro x hx
      unfold Extracted.InstDce.requiredInstructions at hx
      exact (List.mem_filter.mp hx).1
    have mem := key _ (List.getElem_mem hi)
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem mem
    obtain ⟨htf, hpe⟩ := (hblocks b hbf).2 j hj t (by rw [hjv]; exact ht)
    have htg : t.val < g.blocks.val.length := hlen ▸ htf
    refine ⟨htg, ?_⟩
    rw [dce_params sel t.val htf htg, hpe]
    split <;> rfl

end BeamcProofs.Opt.Preserve

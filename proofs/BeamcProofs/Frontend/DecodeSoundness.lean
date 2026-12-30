import BeamcProofs.Frontend.DecodeToFullBeam
import Batteries.Data.List.Lemmas

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam
open Spec

private theorem bind_success {α β : Type} {r : Result α} {next : α → Result β} {out : β}
    (h : Aeneas.Std.bind r next = ok out) :
    ∃ value, r = ok value ∧ next value = ok out := by
  cases r using Result.cases with
  | ret value => exact ⟨value, rfl, by simpa only [bind_ok] using h⟩
  | vis eff k =>
    rw [bind_vis] at h
    exact (ok_not_vis h.symm).elim
  | div =>
    rw [bind_div] at h
    exact (ok_not_div h.symm).elim

/-- LitT slots retain their positions, even for entries that this reference
machine cannot express. Successful reference reads therefore also index LitT. -/
theorem literalValues_length {link : Linkage} {raw : List (alloc.vec.Vec U8)}
    {values : List (Option FullVal)} (h : literalValues link raw = ok values) :
    values.length = raw.length := by
  induction raw generalizing values with
  | nil =>
    have hv : [] = values := Result.ok_injective h
    simp [← hv]
  | cons entry rest ih =>
    rw [literalValues] at h
    obtain ⟨decoded, _, h⟩ := bind_success h
    obtain ⟨tail, ht, h⟩ := bind_success h
    have hv := Result.ok_injective h
    rw [← hv]
    simp only [List.length_cons, ih ht]

/-- A successful projection from the extracted decoder guarantees both table
bounds and one reference literal slot per raw LitT entry. -/
theorem decodedModuleRefines_tables {link : Linkage} {m : BeamModule} {p : FullBeam.Program}
    (h : DecodedModuleRefines link m p) :
    TablesInBounds m ∧ ∃ literals, literalValues link m.literals.val = ok literals ∧
      literals.length = m.literals.length ∧ projectModule link m literals = some p := by
  unfold DecodedModuleRefines moduleToFullBeam at h
  obtain ⟨literals, hl, hp⟩ := bind_success h
  have hp := Result.ok_injective hp
  exact ⟨projection_tables hp, literals, hl, literalValues_length hl, hp⟩

theorem target_is_label {m : BeamModule} {label pc : Nat}
    (h : target m label = some pc) :
    ∃ ins, m.code.val[pc]? = some ins ∧ labelAt ins = some label := by
  obtain ⟨before, after, hsplit, _⟩ := List.lookup_eq_some_iff.mp h
  have hm : (label, pc) ∈ labels m := by simp [hsplit]
  rw [labels, List.mem_filterMap] at hm
  obtain ⟨⟨ins, index⟩, hi, ho⟩ := hm
  cases hl : labelAt ins with
  | none => simp [hl] at ho
  | some named =>
    simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact ⟨ins, List.mk_mem_zipIdx_iff_getElem?.mp hi, hl⟩

/-- Branch resolution preserves both the numeric bytecode label and the
decoded instruction at that label. -/
theorem resolved_pc_is_label {ctx : Context} {label pc : Nat}
    (h : ctx.pc label = some pc) :
    ∃ (index : Nat) (ins : BeamInstr), ctx.module.code.val[index]? = some ins ∧ labelAt ins = some label ∧
      ctx.offsets[index]? = some pc := by
  change (target ctx.module label).bind (fun index : Nat => ctx.offsets[index]?) = some pc at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨index, hi, ho⟩ := h
  obtain ⟨ins, hins, hlabel⟩ := target_is_label hi
  exact ⟨index, ins, hins, hlabel, ho⟩

/-- Successful import resolution selects the original ImpT arity and the
global IDs of the two exact atom strings referenced by that entry. -/
theorem resolved_import {ctx : Context} {i m f a : Nat}
    (h : ctx.import i = some (m, f, a)) :
    ∃ e moduleText functionText, ctx.module.imports.val[i]? = some e ∧
      e.arity.val = a ∧ ctx.module.atoms.val[e.mod_atom.val]? = some moduleText ∧
      ctx.module.atoms.val[e.fun_atom.val]? = some functionText ∧
      ctx.link.names[m]? = some moduleText ∧ ctx.link.names[f]? = some functionText := by
  change (ctx.module.imports.val[i]?).bind (fun e =>
    (atomId ctx.link ctx.module e.mod_atom.val).bind fun modAtom =>
      (atomId ctx.link ctx.module e.fun_atom.val).bind fun funAtom =>
        some (modAtom, funAtom, e.arity.val)) = some (m, f, a) at h
  simp only [Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨e, he, modAtom, hm, funAtom, hf, rfl, rfl, ha⟩ := h
  obtain ⟨mt, ml, mg⟩ := atomId_resolves hm
  obtain ⟨ft, fl, fg⟩ := atomId_resolves hf
  exact ⟨e, mt, ft, he, ha, ml, fl, mg, fg⟩

/-- Projection consumes every instruction in the decoded Code stream,
preserving its operand vector, position, and exactly the lowering at that
position. An unsupported instruction cannot be skipped. -/
theorem instructionPieces_resolves {ctx : Context} {pieces : List (List FullBeam.Instr)}
    {index : Nat} {ins : BeamInstr}
    (projected : instructionPieces ctx = some pieces)
    (source : ctx.module.code.val[index]? = some ins) :
    ∃ (pc : Nat) (piece : List FullBeam.Instr), ctx.offsets[index]? = some pc ∧ pieces[index]? = some piece ∧
      lowerInstruction ctx pc ins = some piece := by
  unfold instructionPieces at projected
  have relation := List.mapM_eq_some_iff_forall₂.mp projected
  have original : ctx.module.code.val.zipIdx[index]? = some (ins, index) := by
    simp [source]
  obtain ⟨bound, atIndex⟩ := List.getElem?_eq_some_iff.mp original
  have bound' : index < pieces.length := relation.length_eq ▸ bound
  have step := relation.get bound bound'
  change (ctx.offsets[(ctx.module.code.val.zipIdx[index]'bound).2]?).bind
    (fun pc => lowerInstruction ctx pc (ctx.module.code.val.zipIdx[index]'bound).1) =
    some pieces[index] at step
  rw [atIndex] at step
  obtain ⟨pc, location, lowered⟩ := Option.bind_eq_some_iff.mp step
  exact ⟨pc, pieces[index], location, List.getElem?_eq_getElem bound', lowered⟩

end BeamcProofs.Frontend

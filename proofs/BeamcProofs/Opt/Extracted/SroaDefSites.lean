import BeamcProofs.Opt.Extracted.SroaScopeEdit
/-
  The definition-site table names defining instructions.

  The production `def_sites` records, for each value, the block parameter or
  the instruction that defines it, or marks it as defined several times. An
  instruction entry always names an instruction among whose destinations the
  value is (`def_sites_sound`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok add1_ok)
open Specret (read_row open_row Values Blocks Functions Instructions)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations)

/-- The definitions an instruction enumerates are its destinations. -/
theorem instr_defs_val {x : ssa.SsaInstr} {out r : Values} (run : opt.ir.instr_defs x out = ok r) :
    r.val = out.val ++ verifierDestinations x := by
  cases x
  case RecvPeek dst has =>
    simp only [opt.ir.instr_defs] at run
    obtain ⟨o1, p1, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [push_ok _ _ _ run, push_ok _ _ _ p1]
    simp [verifierDestinations]
  case CallDirect dsts callee args fail =>
    simp only [opt.ir.instr_defs] at run
    rw [FactOperands.append_uses run]
    simp [verifierDestinations, BeamcProofs.Ssa.deref_val]
  case Prim dsts op args fail =>
    simp only [opt.ir.instr_defs] at run
    rw [FactOperands.append_uses run]
    simp [verifierDestinations, BeamcProofs.Ssa.deref_val]
  all_goals simp only [opt.ir.instr_defs] at run
  all_goals first
    | (cases Result.ok_injective run; simp [verifierDestinations])
    | (rw [push_ok _ _ _ run]; simp [verifierDestinations])

/-- Every instruction entry names an instruction defining the value. -/
def SitesSound (f : ssa.SsaFunction) (d : alloc.vec.Vec opt.cfg.DefSite) : Prop :=
  ∀ (v : ssa.ValId) (b i : U32), d.val[v.val]? = some (.Instr b i) →
    ∃ (bb ii : Nat) (row : ssa.SsaBlock) (x : ssa.SsaInstr), b.val = bb % 2 ^ 32 ∧ i.val = ii % 2 ^ 32 ∧
      f.blocks.val[bb]? = some row ∧ row.instrs.val[ii]? = some x ∧ v ∈ verifierDestinations x

/-- Recording one site keeps every other instruction entry. -/
theorem set_def_instr {d d' : alloc.vec.Vec opt.cfg.DefSite} {v : ssa.ValId} {s : opt.cfg.DefSite}
    (run : opt.cfg.set_def d v s = ok d') (w : ssa.ValId) (b i : U32)
    (at_ : d'.val[w.val]? = some (.Instr b i)) :
    d.val[w.val]? = some (.Instr b i) ∨ (w = v ∧ s = .Instr b i) := by
  unfold opt.cfg.set_def at run
  simp only [lift, bind_ok] at run
  have castV : (UScalar.cast .Usize v).val = v.val := by simp
  split at run
  · obtain ⟨n, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨d1, resized, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, put⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    obtain ⟨_, rfl⟩ := open_row opened
    have spec := alloc.vec.Vec.resize_spec opt.cfg.DefSite.Insts.CoreCloneClone d n opt.cfg.DefSite.Undef rfl
    rw [resized] at spec
    have contents := (WP.spec_ok d1).mp spec
    rw [alloc.vec.Vec.set_val_eq, castV, List.getElem?_set] at at_
    split at at_
    · split at at_ <;> cases at_
    · rw [contents] at at_
      simp only [List.resize, ge_iff_le, Nat.zero_le, ite_true, List.getElem?_append] at at_
      split at at_
      · left
        rw [List.getElem?_take] at at_
        split at at_
        · exact at_
        · cases at_
      · simp [List.getElem?_replicate] at at_
  · obtain ⟨ds, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨undef, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨⟨_, put⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      obtain ⟨_, rfl⟩ := open_row opened
      rw [alloc.vec.Vec.set_val_eq, castV, List.getElem?_set] at at_
      split at at_
      · rename_i same
        split at at_
        · exact .inr ⟨UScalar.eq_of_val_eq same.symm, Option.some.inj at_⟩
        · cases at_
      · exact .inl at_
    · obtain ⟨⟨_, put⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      obtain ⟨_, rfl⟩ := open_row opened
      rw [alloc.vec.Vec.set_val_eq, castV, List.getElem?_set] at at_
      split at at_
      · split at at_ <;> cases at_
      · exact .inl at_

private theorem sites_dests {f : ssa.SsaFunction} {b i : Usize} {blk : ssa.SsaBlock} {x : ssa.SsaInstr}
    {defs : Values} {d out : alloc.vec.Vec opt.cfg.DefSite} {k : Usize}
    (blockAt : f.blocks.val[b.val]? = some blk) (instrAt : blk.instrs.val[i.val]? = some x)
    (dests : ∀ w ∈ defs.val, w ∈ verifierDestinations x) (sound : SitesSound f d)
    (run : opt.cfg.def_sites_loop0_loop1_loop0 d b defs i k = ok out) : SitesSound f out := by
  unfold opt.cfg.def_sites_loop0_loop1_loop0 at run
  refine loop_partial _ (fun (cur, _) => SitesSound f cur) (SitesSound f) ?_ _ sound _ run
  rintro ⟨cur, j⟩ prior
  constructor
  · intro final stop
    simp only [opt.cfg.def_sites_loop0_loop1_loop0.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact prior
  · rintro ⟨next, j'⟩ advance
    simp only [opt.cfg.def_sites_loop0_loop1_loop0.body, lift, bind_ok] at advance
    split at advance
    · obtain ⟨vi, read, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨d1, set, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      intro w b' i' at_
      rcases set_def_instr set w b' i' at_ with old | ⟨rfl, same⟩
      · exact prior w b' i' old
      · simp only [opt.cfg.DefSite.Instr.injEq] at same
        obtain ⟨rfl, rfl⟩ := same
        refine ⟨b.val, i.val, blk, x, ?_, ?_, blockAt, instrAt, dests _ (List.mem_of_getElem? (read_row read))⟩
        · rw [UScalar.cast_val_eq]; rfl
        · rw [UScalar.cast_val_eq]; rfl
    · cases Result.ok_injective advance

private theorem sites_instrs {f : ssa.SsaFunction} {b : Usize} {blk : ssa.SsaBlock}
    {defs : Values} {d : alloc.vec.Vec opt.cfg.DefSite} {i : Usize} {out}
    (blockAt : f.blocks.val[b.val]? = some blk) (sound : SitesSound f d)
    (run : opt.cfg.def_sites_loop0_loop1 d b defs blk.instrs i = ok out) : SitesSound f out.1 := by
  unfold opt.cfg.def_sites_loop0_loop1 at run
  refine loop_partial _ (fun (cur, _, _) => SitesSound f cur) (fun out => SitesSound f out.1) ?_ _ sound _ run
  rintro ⟨cur, scratch, j⟩ prior
  constructor
  · intro final stop
    simp only [opt.cfg.def_sites_loop0_loop1.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact prior
  · rintro ⟨next, scratch', j'⟩ advance
    simp only [opt.cfg.def_sites_loop0_loop1.body] at advance
    split at advance
    · obtain ⟨empty, resized, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨x, read, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨listed, enumerated, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨d1, inner, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      have spec := alloc.vec.Vec.resize_spec ssa.ValId.Insts.CoreCloneClone scratch 0#usize 0#u32 rfl
      rw [resized] at spec
      have emptyVal : empty.val = [] := by
        have := (WP.spec_ok empty).mp spec
        simpa [List.resize] using this
      have listedVal := instr_defs_val enumerated
      rw [emptyVal, List.nil_append] at listedVal
      exact sites_dests blockAt (read_row read) (fun w member => listedVal ▸ member) prior inner
    · cases Result.ok_injective advance

private theorem sites_params {f : ssa.SsaFunction} {b : Usize} {blk : ssa.SsaBlock}
    {d : alloc.vec.Vec opt.cfg.DefSite} {p : Usize} {out}
    (sound : SitesSound f d) (run : opt.cfg.def_sites_loop0_loop0 d b blk p = ok out) :
    SitesSound f out.1 ∧ out.2 = blk.instrs := by
  unfold opt.cfg.def_sites_loop0_loop0 at run
  refine loop_partial _ (fun (cur, _) => SitesSound f cur) (fun out => SitesSound f out.1 ∧ out.2 = blk.instrs)
    ?_ _ sound _ run
  rintro ⟨cur, j⟩ prior
  constructor
  · intro final stop
    simp only [opt.cfg.def_sites_loop0_loop0.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact ⟨prior, rfl⟩
  · rintro ⟨next, j'⟩ advance
    simp only [opt.cfg.def_sites_loop0_loop0.body, lift, bind_ok] at advance
    split at advance
    · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨d1, set, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      intro w b' i' at_
      rcases set_def_instr set w b' i' at_ with old | ⟨_, same⟩
      · exact prior w b' i' old
      · cases same
    · cases Result.ok_injective advance

/-- **An instruction entry of the production table names an instruction
defining the value.** -/
theorem def_sites_sound {f : ssa.SsaFunction} {d : alloc.vec.Vec opt.cfg.DefSite}
    (run : opt.cfg.def_sites f = ok d) : SitesSound f d := by
  unfold opt.cfg.def_sites at run
  obtain ⟨d0, resized, run⟩ := (bind_eq_ok _ _ _).mp run
  have spec := alloc.vec.Vec.resize_spec opt.cfg.DefSite.Insts.CoreCloneClone (alloc.vec.Vec.new _)
    (alloc.vec.Vec.len f.val_types) opt.cfg.DefSite.Undef rfl
  rw [resized] at spec
  have contents := (WP.spec_ok d0).mp spec
  have start : SitesSound f d0 := by
    intro v b i at_
    rw [contents] at at_
    simp [List.resize, alloc.vec.Vec.new, List.getElem?_replicate] at at_
  unfold opt.cfg.def_sites_loop0 at run
  refine loop_partial _ (fun (cur, _, _) => SitesSound f cur) (SitesSound f) ?_ _ start _ run
  rintro ⟨cur, b, scratch⟩ prior
  constructor
  · intro final stop
    simp only [opt.cfg.def_sites_loop0.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact prior
  · rintro ⟨next, b', scratch'⟩ advance
    simp only [opt.cfg.def_sites_loop0.body] at advance
    split at advance
    · obtain ⟨blk, read, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨d1, rows⟩, params, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨d2, _⟩, instrs, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      obtain ⟨sound1, rowsIs⟩ := sites_params prior params
      simp only at rowsIs
      subst rowsIs
      exact sites_instrs (read_row read) sound1 instrs
    · cases Result.ok_injective advance

end BeamcProofs.Opt.Extracted.Sroa

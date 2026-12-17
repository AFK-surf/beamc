/-
`IMAGE-ATOMS` (V1b, with V5's `Stmt.imageAtoms`): the program `finish_checked` returns carries the
Mach program's atom table, name for name. `finish_checked` returns the ends' encoding `out` only
after `verify_encoded_layout` accepted it for `mach`; that validator ends in `finish_walk_sites`,
which runs `meta::check`, which runs `check_atoms` (`check_atoms_sound`: `out.atom_table` is
`mach.atom_table`); the program returned is `out` with only its reflection, rodata and walk fields
replaced. With `CompileSpec.atoms` (the orchestration's own check) the image's atoms are the
lifted program's.
-/
import BeamcProofs.Top.Orch
import BeamcProofs.EncodeVerifyAtoms

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace BeamcProofs.Top.Orch
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt BeamcProofs.Top

set_option hygiene false in
/-- `let r ← call; let cf ← r?; match cf …` in `h : … = ok y` for a successful `y`, once `rr`
(the call's result) is in scope: `rr` is `Ok v` and `h` continues with `v`. -/
macro "qbr " rr:ident v:ident : tactic => `(tactic| (
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases $rr:ident with $v | e
    rotate_left
    · exfalso
      have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
      subst hcf'
      simp [bind_ok, residual_err] at h
    have hcf' := Result.ok_injective ((branch_ok $v).symm.trans hcf)
    subst hcf'
    try dsimp only at h))

set_option hygiene false in
/-- `let r ← call; let cf ← r?; match cf …` in `h`: the call (`hr`) returned `Ok v`. -/
macro "qok " hr:ident v:ident : tactic => `(tactic| (
    try dsimp only at h
    obtain ⟨rr, $hr, h⟩ := (bind_eq_ok _ _ _).mp h
    qbr rr $v))

/-- `meta::check` accepting: the expected StackMap rows `sm` it built were each found at their pc
(`sm_rows_found`), the layout's code ranges are disjoint (`ranges_disjoint` over `layout_ranges`,
with `beamc_xret` not at 0) and `check_atoms`
accepted. -/
theorem meta_check_parts (prog : mach.PhysMachProgram) (out : BeamcCore.Verify.encode.CompiledProgram)
    (a : Slice Std.U32) (b : Slice Std.Usize) (e : BeamcCore.Verify.encode.verify.Entries)
    (h : BeamcCore.Verify.encode.verify.meta.check prog out a b e = ok (.Ok ())) :
    (∃ v, BeamcCore.Verify.encode.verify.meta.layout_ranges prog out e = ok (some v) ∧
      BeamcCore.Verify.encode.verify.meta.ranges_disjoint (alloc.vec.Vec.len out.text)
        (alloc.vec.Vec.deref v) = ok true ∧ e.xret.1 ≠ 0#u32) ∧
    BeamcCore.Verify.encode.verify.meta.check_atoms prog out = ok (.Ok ()) := by
  unfold BeamcCore.Verify.encode.verify.meta.check at h
  try dsimp only at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨sm, ln, runOk, s, s1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases runOk
  · exfalso
    cases Result.ok_injective h
  · qok h1 v1
    try dsimp only at h
    obtain ⟨bs, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases bs
    · exfalso
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    qok h2 v2
    try dsimp only at h
    obtain ⟨o, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    cases o with
    | none =>
      exfalso
      dsimp only at h
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    | some v =>
    dsimp only at h
    obtain ⟨bd, hbd, h⟩ := (bind_eq_ok _ _ _).mp h
    cases bd
    · exfalso
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    obtain ⟨x0, x1, hxr⟩ : ∃ x0 x1, e.xret = (x0, x1) := ⟨_, _, rfl⟩
    simp only [hxr, ↓reduceIte] at h
    by_cases hx0 : x0 = 0#u32
    · exfalso
      simp only [hx0, ↓reduceIte] at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    have h2 : (if x0 = 0#u32 then _ else _) = ok (core.result.Result.Ok ()) := h
    rw [if_neg hx0] at h2
    clear h
    have h := h2
    clear h2
    refine ⟨⟨v, hv, hbd, by rw [hxr]; exact hx0⟩, ?_⟩
    qok h3 v3
    qok h4 v4
    try dsimp only at h
    obtain ⟨rr, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    cases rr with
    | Err e =>
      exfalso
      have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
      subst hcf'
      simp [bind_ok, residual_err] at h
    | Ok u =>
      cases u
      exact hr

/-- `meta::check` accepting: its `check_atoms` accepted. -/
theorem meta_check_atoms (prog : mach.PhysMachProgram) (out : BeamcCore.Verify.encode.CompiledProgram)
    (a : Slice Std.U32) (b : Slice Std.Usize) (e : BeamcCore.Verify.encode.verify.Entries)
    (h : BeamcCore.Verify.encode.verify.meta.check prog out a b e = ok (.Ok ())) :
    BeamcCore.Verify.encode.verify.meta.check_atoms prog out = ok (.Ok ()) :=
  (meta_check_parts prog out a b e h).2

/-- `finish_walk_sites` accepting: it ran `meta::check`, which accepted. -/
theorem finish_walk_sites_meta (prog : mach.PhysMachProgram)
    (out : BeamcCore.Verify.encode.CompiledProgram) (wit : BeamcCore.Verify.encode.EncodeWitness)
    (chunks : alloc.vec.Vec BeamcCore.Verify.encode.verify.WalkChunk) (x)
    (h : BeamcCore.Verify.encode.verify.finish_walk_sites prog out wit chunks = ok (.Ok x)) :
    ∃ a b e, BeamcCore.Verify.encode.verify.meta.check prog out a b e = ok (.Ok ()) := by
  unfold BeamcCore.Verify.encode.verify.finish_walk_sites at h
  try dsimp only at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨labelBases, spBases⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨spPcs1, seen1, master, mout1, entries, ok1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  · split at h
    · qok h1 v1
      qok h2 v2
      try dsimp only at h
      obtain ⟨⟨rr, m1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      qbr rr val
      qok h3 v3
      qok h4 v4
      try dsimp only at h
      obtain ⟨rr5, hr5, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
      cases rr5 with
      | Err e =>
        exfalso
        have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
        subst hcf'
        simp [bind_ok, residual_err] at h
      | Ok u =>
        cases u
        exact ⟨_, _, _, hr5⟩
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      simp at h

/-- `verify_encoded_layout` accepting: its `meta::check` accepted. -/
theorem verify_encoded_layout_meta (prog : mach.PhysMachProgram)
    (out : BeamcCore.Verify.encode.CompiledProgram) (w : BeamcCore.Verify.encode.EncodeWitness) (x)
    (h : BeamcCore.Verify.encode.verify.verify_encoded_layout prog out w = ok (.Ok x)) :
    ∃ a b e, BeamcCore.Verify.encode.verify.meta.check prog out a b e = ok (.Ok ()) := by
  unfold BeamcCore.Verify.encode.verify.verify_encoded_layout at h
  try dsimp only at h
  unfold BeamcCore.Verify.encode.verify.verify_encoded_layout_loop at h
  let n := (alloc.vec.Vec.len prog.functions).val
  exact loop_ind _ (fun (z : alloc.vec.Vec BeamcCore.Verify.encode.verify.PreparedFunc × Std.Usize) =>
      n - z.2.val)
    (fun _ => True)
    (fun r => ∀ x, r = .Ok x →
      ∃ a b e, BeamcCore.Verify.encode.verify.meta.check prog out a b e = ok (.Ok ()))
    (by
      rintro ⟨pre, fi⟩ -
      simp only [BeamcCore.Verify.encode.verify.verify_encoded_layout_loop.body]
      split
      · rename_i hlt
        constructor
        · intro y hy
          obtain ⟨rr, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨cf, hcf, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases rr with
          | Err e =>
            have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
            subst hcf'
            simp only [residual_err, bind_ok] at hy
            have hy' := Result.ok_injective hy
            simp only [done.injEq] at hy'
            subst hy'
            intro x hx
            cases hx
          | Ok v =>
            have hcf' := Result.ok_injective ((branch_ok v).symm.trans hcf)
            subst hcf'
            try dsimp only at hy
            obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            simp at hy
        · intro x' hx
          refine ⟨trivial, ?_⟩
          obtain ⟨rr, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨cf, hcf, hx⟩ := (bind_eq_ok _ _ _).mp hx
          cases rr with
          | Err e =>
            have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
            subst hcf'
            simp [residual_err, bind_ok] at hx
          | Ok v =>
            have hcf' := Result.ok_injective ((branch_ok v).symm.trans hcf)
            subst hcf'
            try dsimp only at hx
            obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
            obtain ⟨fi1, hfi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
            have hx' := Result.ok_injective hx
            simp only [cont.injEq] at hx'
            subst hx'
            have h1 := add1_ok _ _ hfi1
            have hlt' : fi.val < n := hlt
            dsimp only
            omega
      · constructor
        · intro y hy x hx
          subst hx
          try dsimp only at hy
          obtain ⟨rr, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          obtain ⟨cf, hcf, hy⟩ := (bind_eq_ok _ _ _).mp hy
          cases rr with
          | Err e =>
            exfalso
            have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
            subst hcf'
            simp [residual_err, bind_ok] at hy
          | Ok v =>
            have hcf' := Result.ok_injective ((branch_ok v).symm.trans hcf)
            subst hcf'
            try dsimp only at hy
            obtain ⟨chunks1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
            obtain ⟨r1, hr1, hy⟩ := (bind_eq_ok _ _ _).mp hy
            cases r1 with
            | Err e => simp at hy
            | Ok t => exact finish_walk_sites_meta prog out w chunks1 t hr1
        · intro x' hx
          try dsimp only at hx
          obtain ⟨rr, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
          obtain ⟨cf, hcf, hx⟩ := (bind_eq_ok _ _ _).mp hx
          cases rr with
          | Err e =>
            have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
            subst hcf'
            simp [residual_err, bind_ok] at hx
          | Ok v =>
            have hcf' := Result.ok_injective ((branch_ok v).symm.trans hcf)
            subst hcf'
            try dsimp only at hx
            obtain ⟨_, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
            obtain ⟨r1, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
            cases r1 with
            | Err e => cases Result.ok_injective hx
            | Ok t => cases Result.ok_injective hx) _ _ trivial h x rfl

/-- The certified build's validator: its pre-check passed and `verify_encoded_layout` accepted
(with the witness the pre-check rebuilt). -/
theorem certified_layout (m : mach.PhysMachProgram) (out : BeamcCore.Verify.encode.CompiledProgram)
    (w : BeamcCore.Verify.encode.EncodeWitness) (x)
    (h : BeamcCore.Verify.encode.verify.verify_encoded_layout_certified m out w = ok (.Ok x)) :
    ∃ w', BeamcCore.Verify.encode.verify.verify_encoded_layout m out w' = ok (.Ok x) := by
  unfold BeamcCore.Verify.encode.verify.verify_encoded_layout_certified at h
  try dsimp only at h
  obtain ⟨⟨v, pt, ok1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ok1
  · exfalso
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  · obtain ⟨xb, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases xb
    · exfalso
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    obtain ⟨ib, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases ib
    · exfalso
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    obtain ⟨eb, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases eb
    · exfalso
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    obtain ⟨rb, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases rb
    · exfalso
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    -- every primitive descriptor is of a certified kind (`prims_certified`)
    obtain ⟨pb, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases pb
    · exfalso
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    exact ⟨_, h⟩

/-- `finish_checked` accepting (either build mode): it returns the ends' encoding `out`, which
`verify_encoded_layout` accepted for `mach`, with only its reflection, rodata and walk fields
replaced. -/
theorem finish_checked_layout {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    (m : mach.PhysMachProgram) (target : Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1)) :
    ∃ out w x, BeamcCore.Verify.encode.verify.verify_encoded_layout m out w = ok (.Ok x) ∧
      img.atom_table = out.atom_table := by
  unfold BeamcCore.Orch.finish_checked at h
  try dsimp only at h
  obtain ⟨⟨rr, ends1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  cases rr with
  | Err e =>
    exfalso
    have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf)
    subst hcf'
    simp [residual_err, bind_ok] at h
  | Ok val =>
    have hcf' := Result.ok_injective ((branch_ok val).symm.trans hcf)
    subst hcf'
    obtain ⟨out, w⟩ := val
    try dsimp only at h
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    split at h
    · exfalso
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      simp at h
    · cases c
      · obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
        cases r1 with
        | Err e =>
          exfalso
          have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf1)
          subst hcf'
          simp [residual_err, bind_ok] at h
        | Ok val1 =>
          refine ⟨out, w, val1, hr1, ?_⟩
          have hcf' := Result.ok_injective ((branch_ok val1).symm.trans hcf1)
          subst hcf'
          obtain ⟨sites, steps, rets⟩ := val1
          try dsimp only at h
          obtain ⟨⟨r2, ends2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
          cases r2 with
          | Err e =>
            exfalso
            have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf2)
            subst hcf'
            simp [residual_err, bind_ok] at h
          | Ok val2 =>
            have hcf' := Result.ok_injective ((branch_ok val2).symm.trans hcf2)
            subst hcf'
            obtain ⟨atoms, tail, localFuns⟩ := val2
            try dsimp only at h
            obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
            try dsimp only at h
            split at h
            · obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
              try dsimp only at h
              split at h
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
              obtain ⟨i4, -, h⟩ := (bind_eq_ok _ _ _).mp h
              try dsimp only at h
              split at h
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
              obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
              try dsimp only at h
              split at h
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
              · try dsimp only at h
                obtain ⟨⟨r3, v⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                cases r3
                · have h' := Result.ok_injective h
                  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
                  rw [← h'.1]
                · exfalso
                  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  simp at h
            · exfalso
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              simp at h

      · obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
        cases r1 with
        | Err e =>
          exfalso
          have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf1)
          subst hcf'
          simp [residual_err, bind_ok] at h
        | Ok val1 =>
          obtain ⟨w', hw'⟩ := certified_layout m out w val1 hr1
          refine ⟨out, w', val1, hw', ?_⟩
          have hcf' := Result.ok_injective ((branch_ok val1).symm.trans hcf1)
          subst hcf'
          obtain ⟨sites, steps, rets⟩ := val1
          try dsimp only at h
          obtain ⟨⟨r2, ends2⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
          cases r2 with
          | Err e =>
            exfalso
            have hcf' := Result.ok_injective ((branch_err e).symm.trans hcf2)
            subst hcf'
            simp [residual_err, bind_ok] at h
          | Ok val2 =>
            have hcf' := Result.ok_injective ((branch_ok val2).symm.trans hcf2)
            subst hcf'
            obtain ⟨atoms, tail, localFuns⟩ := val2
            try dsimp only at h
            obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
            try dsimp only at h
            split at h
            · obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
              try dsimp only at h
              split at h
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
              obtain ⟨i4, -, h⟩ := (bind_eq_ok _ _ _).mp h
              try dsimp only at h
              split at h
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
              obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
              try dsimp only at h
              split at h
              · exfalso
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                simp at h
              · try dsimp only at h
                obtain ⟨⟨r3, v⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
                cases r3
                · have h' := Result.ok_injective h
                  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h'
                  rw [← h'.1]
                · exfalso
                  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
                  simp at h
            · exfalso
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
              simp at h

/-- **`IMAGE-ATOMS`**: the program `finish_checked` returns (either build mode) has the Mach
program's atom table, name for name (`check_atoms_sound` through `verify_encoded_layout`). -/
theorem finish_checked_atoms {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    (m : mach.PhysMachProgram) (target : Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1)) :
    img.atom_table.val = m.atom_table.val := by
  obtain ⟨out, w, x, hv, himg⟩ := finish_checked_layout ends e0 e1 m target c img h
  obtain ⟨a, b, e, hm⟩ := verify_encoded_layout_meta m out w x hv
  rw [himg]
  exact BeamcProofs.EncodeVerify.Atoms.check_atoms_sound m out (meta_check_atoms m out a b e hm)

/-- **`IMAGE-ATOMS`, composed**: for a run of the orchestration (`compile_program_with_spec`: the
stages `st` and the ends' `finish_checked`), the returned program's atom table is the lifted
program's (`CompileSpec.atoms`, the orchestration's own check). -/
theorem compiled_atoms {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    {mode : Std.U64} {raw : List (Slice Std.U8)} {target : Target} {w : witness.ProgramWitness}
    {extra : Slice ssa.FuncId} {st : Stages} (hs : CompileSpec mode raw target w extra st)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 st.mach target (certified mode) = ok (.Ok img, e1)) :
    img.atom_table.val = st.core.atom_table.val :=
  (finish_checked_atoms ends e0 e1 st.mach target (certified mode) img h).trans hs.atoms

end BeamcProofs.Top.Orch

import BeamcProofs.CertCheck.BootStart
import BeamcProofs.CertCheck.PathRank
import BeamcProofs.CertCheck.RegFile
import BeamcProofs.CertCheck.ArenaOk
import BeamcProofs.RouteB.Checker.WexpandRows
import BeamcProofs.CertCheck.AddSound
import BeamcProofs.CertCheck.AddReach

/-!
# Boot: the entry cut's start registers (rule 12, `start_sound`, P3)

At the entry cut `entry_ok` accepts only two meanings: `Val(param j)` at `abi.arg_locs[j]` and
`EntryWord`. So the start-contract loop (`path_loop1`) binds, in each register, either the
`Val u` node of an entry parameter whose argument location is that register, or a `Csr` node.

* `entry_ok_spec`: what `entry_ok` accepts, per entry location.
* `wexpand_val`: `wexpand` returns a `Val` node itself (`row`'s `Val` arm).
* `path_loop0_entry`: the start-contract loop changes only the register table and the terms;
  every binding is an `EntryReg`, every term a parameter's `Val` node (`start_term`, R3 `37a234b7`).

`entry_ok` checks that an `EntryWord reg` sits in `Reg reg` with `reg < 256` (R3 `a717dbdc`). One
named premise: `ArgsInRegs` (the ABI's argument locations are registers; an instance property of
the `Abi`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BootEntry

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds)
open BeamcProofs.CertCheck.RegFile (Sorted reg_set_spec)

/-! ## `entry_ok` -/

theorem machLoc_eq_true {a b : BeamcCore.Opt.certfmt.MachLoc}
    (h : BeamcCore.Opt.certfmt.MachLoc.Insts.CoreCmpPartialEqMachLoc.eq a b = ok true) : a = b := by
  unfold BeamcCore.Opt.certfmt.MachLoc.Insts.CoreCmpPartialEqMachLoc.eq at h
  cases a <;> cases b <;>
    simp_all [read_discriminant, BeamcCore.Opt.certfmt.MachLoc.read_discriminant, core.cmp.impls.PartialEqU32.eq, core.cmp.impls.PartialEqI32.eq,
      lift]

/-- The parameter search: a `true` result names a parameter `u` whose argument location is `l`. -/
theorem entry_inner {v : alloc.vec.Vec BeamcCore.Opt.certfmt.MachLoc} {ps : alloc.vec.Vec U32}
    {l : BeamcCore.Opt.certfmt.MachLoc} {u : U32} {j : Usize} {r : Bool}
    (h : certcheck_mach.path_check.entry_ok_loop0_loop0 v ps l u false j = ok r) :
    r = true → ∃ j' : Nat, ps.val[j']? = some u ∧ v.val[j']? = some l := by
  unfold certcheck_mach.path_check.entry_ok_loop0_loop0 at h
  refine loop_success _ (fun x => x.1 = true → ∃ j' : Nat, ps.val[j']? = some u ∧ v.val[j']? = some l)
    (fun r => r = true → ∃ j' : Nat, ps.val[j']? = some u ∧ v.val[j']? = some l) ?_ ?_ _ _
    (by simp) h
  · rintro ⟨fd, j⟩ ⟨fd', j'⟩ inv step
    unfold certcheck_mach.path_check.entry_ok_loop0_loop0.body at step
    try dsimp only at step
    split at step
    · obtain ⟨vi, hvi, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨f1, hf1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      obtain ⟨rfl, -⟩ := step
      intro hf
      split at hf1
      · rename_i hvu
        obtain ⟨ml, hml, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
        obtain ⟨b, hb, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
        split at hf1
        · rename_i hbt
          obtain ⟨hlj, hvi'⟩ := vidx_ok _ _ _ hvi
          obtain ⟨hlj2, hml'⟩ := vidx_ok _ _ _ hml
          subst hbt
          have e := machLoc_eq_true hb
          refine ⟨j.val, ?_, ?_⟩
          · rw [List.getElem?_eq_getElem hlj, ← hvi', hvu]
          · rw [List.getElem?_eq_getElem hlj2, ← hml', e]
        · ok_inj hf1; subst hf1; exact inv hf
      · ok_inj hf1; subst hf1; exact inv hf
    · ok_inj step
  · rintro ⟨fd, j⟩ r inv step
    unfold certcheck_mach.path_check.entry_ok_loop0_loop0.body at step
    try dsimp only at step
    split at step
    · obtain ⟨vi, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨f1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
    · ok_inj step; subst step; exact inv

/-- What `entry_ok` accepts at one entry location: `Val(u)` of a parameter `u` whose argument
location is this one, or an `EntryWord reg` in `Reg reg`, a register below 256 (R3 `a717dbdc`). -/
def EntryLoc (ps : List U32) (al : List BeamcCore.Opt.certfmt.MachLoc)
    (e : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning) : Prop :=
  (∃ lane u, e.2 = .Val lane (.Val u) ∧ ∃ j : Nat, ps[j]? = some u ∧ al[j]? = some e.1) ∨
    ∃ reg : U32, e.2 = .EntryWord reg ∧ e.1 = .Reg reg ∧ reg.val < 256

/-- **`entry_ok`**: every entry location is an `EntryLoc`. -/
theorem entry_ok_spec {f : BeamcCore.Opt.ssa.SsaFunction} {k : BeamcCore.Opt.certfmt.ContractExt}
    {abi : certcheck_mach.path_check.Abi} {b0 : BeamcCore.Opt.ssa.SsaBlock}
    (hb0 : f.blocks.val[0]? = some b0)
    (h : certcheck_mach.path_check.entry_ok f k abi = ok true) :
    ∀ e ∈ k.mach_locs.val, EntryLoc b0.params.val abi.arg_locs.val e := by
  unfold certcheck_mach.path_check.entry_ok at h
  obtain ⟨sb, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hl0, hsb'⟩ := vidx_ok _ _ _ hsb
  have hsb0 : sb = b0 := by
    have e0 : (0#usize : Usize).val = 0 := by simp
    rw [← e0, List.getElem?_eq_getElem hl0] at hb0; cases hb0; exact hsb'
  subst hsb0
  unfold certcheck_mach.path_check.entry_ok_loop0 at h
  have post := loop_success _
    (fun x : Bool × Usize => x.1 = true →
      ∀ i (hi : i < x.2.val) (hik : i < k.mach_locs.val.length),
        EntryLoc sb.params.val abi.arg_locs.val k.mach_locs.val[i])
    (fun r => r = true → ∀ e ∈ k.mach_locs.val, EntryLoc sb.params.val abi.arg_locs.val e)
    ?_ ?_ _ _ (fun _ i hi => absurd hi (by simp)) h
  · exact post rfl
  · rintro ⟨ok1, i⟩ ⟨ok2, i'⟩ inv step
    unfold certcheck_mach.path_check.entry_ok_loop0.body at step
    try dsimp only at step
    split at step
    · by_cases hok1 : ok1 = true
      · rw [if_pos hok1] at step
        obtain ⟨⟨l, mng⟩, hlm, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hli, hlm'⟩ := vidx_ok _ _ _ hlm
        -- one more location checked: the new one is an `EntryLoc` when the flag stays up
        have next : ∀ (good : ok2 = true → EntryLoc sb.params.val abi.arg_locs.val (l, mng))
            (hi1 : i'.val = i.val + 1) (hok : ok2 = true → ok1 = true),
            ok2 = true → ∀ i0 (hi : i0 < i'.val) (hik : i0 < k.mach_locs.val.length),
              EntryLoc sb.params.val abi.arg_locs.val k.mach_locs.val[i0] := by
          intro good hi1 hok hok2 i0 hi hik
          rcases Nat.lt_or_ge i0 i.val with lt | ge
          · exact inv (hok hok2) i0 lt hik
          · have : i0 = i.val := by omega
            subst this
            rw [show k.mach_locs.val[i.val] = (l, mng) from hlm'.symm]
            exact good hok2
        cases mng with
        | Val lane ve =>
          cases ve
          case Val u =>
            try dsimp only at step
            obtain ⟨found, hfound, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
            ok_inj step
            obtain ⟨rfl, rfl⟩ := step
            exact next (fun hf => Or.inl ⟨lane, u, rfl, entry_inner hfound hf⟩)
              (BeamcProofs.Ssa.add1_ok _ _ hi2) (fun _ => hok1)
          all_goals
            try dsimp only at step
            obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
            ok_inj step
            obtain ⟨rfl, rfl⟩ := step
            exact next (fun hf => by cases hf) (BeamcProofs.Ssa.add1_ok _ _ hi2) (fun _ => hok1)
        | EntryWord reg =>
          try dsimp only at step
          obtain ⟨at', hat, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
          ok_inj step
          obtain ⟨rfl, rfl⟩ := step
          refine next (fun hf => ?_) (BeamcProofs.Ssa.add1_ok _ _ hi2) (fun _ => hok1)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
          obtain ⟨hlt, hat'⟩ := hf
          subst hat'
          exact Or.inr ⟨reg, rfl, machLoc_eq_true hat, by scalar_tac⟩
      · rw [if_neg hok1] at step; ok_inj step
    · ok_inj step
  · rintro ⟨ok1, i⟩ r inv step
    unfold certcheck_mach.path_check.entry_ok_loop0.body at step
    try dsimp only at step
    split at step
    · rename_i hlt
      split at step
      · obtain ⟨⟨l, mng⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases mng with
        | Val lane ve =>
          cases ve <;> (try dsimp only at step) <;>
            first
            | (obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
               obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
               ok_inj step)
            | (obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
               ok_inj step)
        | EntryWord reg =>
          try dsimp only at step
          obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          ok_inj step
      · ok_inj step; subst step; intro h; simp_all
    · rename_i hge
      ok_inj step; subst step
      intro hr e he
      obtain ⟨i0, hi0, rfl⟩ := List.getElem_of_mem he
      have hge' : ¬ i.val < k.mach_locs.val.length := by
        intro hlt; apply hge; simpa [alloc.vec.Vec.len] using hlt
      exact inv hr i0 (show i0 < i.val by omega) hi0

/-! ## `wexpand` of a `Val` node -/

open BeamcProofs.RouteB.Cut.Wexpand (Grows RowSound wexpand_sound_of row_grows)

/-- A `Val` node expands to itself (the node is in the arena). -/
def ValSelf (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (x r : U32) : Prop :=
  x.val < ar.nodes.val.length ∧ ∀ k, ar.nodes.val[x.val]? = some (.Val k) → r = x

theorem valSelf_mono {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {x r : U32} (g : Grows ar ar')
    (h : ValSelf ar x r) : ValSelf ar' x r := by
  obtain ⟨lt, h⟩ := h
  refine ⟨lt_of_lt_of_le lt g.1.length_le, fun k hk => h k ?_⟩
  have e := BeamcProofs.RouteB.Cut.Wexpand.prefix_get g.1 (List.getElem?_eq_getElem lt)
  rw [hk] at e
  rw [List.getElem?_eq_getElem lt, e]

theorem rowSound_valSelf (lits : certcheck_word.Lits) (alive : Slice U32) (epoch : U32) :
    RowSound lits alive epoch ValSelf := by
  intro ar memo top r ar' h
  have gr := row_grows h
  refine ⟨gr, fun hr _ _ => ?_⟩
  unfold certcheck_word.row at h
  obtain ⟨n1, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hg' := BeamcProofs.CertCheck.ArenaOk.get_ok hg
  have hlt : top.val < ar.nodes.val.length := (List.getElem?_eq_some_iff.mp hg').1
  refine ⟨lt_of_lt_of_le hlt gr.1.length_le, fun k hk => ?_⟩
  have e := BeamcProofs.RouteB.Cut.Wexpand.prefix_get gr.1 hg'
  rw [hk] at e
  cases e
  try dsimp only at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  ok_inj h
  obtain ⟨hir, -⟩ := h
  subst hir
  rcases BeamcProofs.RouteB.Cut.Wexpand.alive_leaf_cases hi with e | e
  · exact e
  · exact absurd e hr

/-- **`wexpand` of a `Val` node** returns the node itself (when it returns a node). -/
theorem wexpand_val {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {lits : certcheck_word.Lits}
    {alive : Slice U32} {x w ep : U32} {work work' : U64} {k : U32}
    (h : certcheck_word.wexpand ar lits alive x ep work = ok (w, ar', work'))
    (hx : ar.nodes.val[x.val]? = some (.Val k)) (hw : w ≠ ssa_sym.sym.NONE) :
    w = x ∧ Grows ar ar' := by
  obtain ⟨g, hg⟩ := wexpand_sound_of (Good := ValSelf) (fun _ _ _ _ g v => valSelf_mono g v)
    (rowSound_valSelf _ _ _) h
  exact ⟨(hg hw).2 k (BeamcProofs.RouteB.Cut.Wexpand.prefix_get g.1 hx), g⟩

/-! ## The start-contract loop at the entry -/

/-- An entry location with its premises: `Val(param j)` in the register `abi.arg_locs[j]`
(`ArgsInRegs`), or `EntryWord reg` in `Reg reg`, a register below 256 (`entry_ok`). -/
def EntryLocR (ps : List U32) (al : List BeamcCore.Opt.certfmt.MachLoc)
    (e : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning) : Prop :=
  (∃ lane u, e.2 = .Val lane (.Val u) ∧ ∃ (j : Nat) (r : U32), ps[j]? = some u ∧ al[j]? = some (.Reg r) ∧
    e.1 = .Reg r) ∨
  (∃ reg : U32, e.2 = .EntryWord reg ∧ e.1 = .Reg reg ∧ reg.val < 256) ∨
  (∃ lane u, e.2 = .Val lane (.Val u) ∧ ∃ (j : Nat) (off : U32), ps[j]? = some u ∧
    al[j]? = some (.CtxWord off) ∧ e.1 = .CtxWord off)

/-- **`ArgsInRegs`** (named premise, an instance property of the `Abi`): every argument location
is a register. -/
def ArgsInRegs (abi : certcheck_mach.path_check.Abi) : Prop :=
  ∀ l ∈ abi.arg_locs.val, ∃ r, l = .Reg r

theorem entryLocR_of {ps : List U32} {abi : certcheck_mach.path_check.Abi}
    {k : BeamcCore.Opt.certfmt.ContractExt} (ar : ArgsInRegs abi)
    {e : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning} (_he : e ∈ k.mach_locs.val)
    (h : EntryLoc ps abi.arg_locs.val e) : EntryLocR ps abi.arg_locs.val e := by
  obtain ⟨l, mng⟩ := e
  rcases h with ⟨lane, u, h2, j, hj, hal⟩ | ⟨reg, h2⟩
  · obtain ⟨r, rfl⟩ := ar l (List.mem_of_getElem? hal)
    exact Or.inl ⟨lane, u, h2, j, r, hj, hal, rfl⟩
  · exact Or.inr (Or.inl ⟨reg, h2.1, h2.2.1, h2.2.2⟩)

/-- **The ABI's argument locations are registers or `ctx` words** (`cut_abi`: the first `|cArgs|`
parameters in registers, the rest at `CtxWord (104 + 8 (j - |cArgs|))`; G7's `ArgLocsCut`). -/
def ArgsInRegsCtx (abi : certcheck_mach.path_check.Abi) : Prop :=
  ∀ l ∈ abi.arg_locs.val, (∃ r, l = .Reg r) ∨ ∃ off, l = .CtxWord off

theorem entryLocR_of_regsCtx {ps : List U32} {abi : certcheck_mach.path_check.Abi}
    {k : BeamcCore.Opt.certfmt.ContractExt} (ar : ArgsInRegsCtx abi)
    {e : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning} (_he : e ∈ k.mach_locs.val)
    (h : EntryLoc ps abi.arg_locs.val e) : EntryLocR ps abi.arg_locs.val e := by
  obtain ⟨l, mng⟩ := e
  rcases h with ⟨lane, u, h2, j, hj, hal⟩ | ⟨reg, h2⟩
  · rcases ar l (List.mem_of_getElem? hal) with ⟨r, rfl⟩ | ⟨off, rfl⟩
    · exact Or.inl ⟨lane, u, h2, j, r, hj, hal, rfl⟩
    · exact Or.inr (Or.inr ⟨lane, u, h2, j, off, hj, hal, rfl⟩)
  · exact Or.inr (Or.inl ⟨reg, h2.1, h2.2.1, h2.2.2⟩)

/-- **A `ctx`-word start fact** (`start_loc` on `Val(param j)` at `CtxWord off`, #1754's memory
locations): an 8-byte write list entry whose value node is the parameter's `Val u` node and whose
address node evaluates to the `Ctx` node's word plus `off` (`loc_node`: `Ctx + Imm off`, through
`Arena::add`'s folding) in every later arena. -/
def EntryMem (A : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : List U32) (al : List BeamcCore.Opt.certfmt.MachLoc)
    (x : U32 × U8 × U32) : Prop :=
  x.2.1 = 8#u8 ∧ ∃ (j : Nat) (u off c : U32), ps[j]? = some u ∧ al[j]? = some (.CtxWord off) ∧
    (A.overflow = false → A.nodes.val[x.2.2.val]? = some (.Val u) ∧ A.nodes.val[c.val]? = some .Ctx) ∧
    (∀ (ρ : Nat → BitVec 64) (T : BeamcCore.Opt.ssa_sym.sym.Arena),
      BeamcProofs.CertCheck.AddSound.SumVal ρ T → A.nodes.val <+: T.nodes.val → A.overflow = false →
      ρ x.1.val = ρ c.val + BitVec.ofNat 64 off.val) ∧
    ∀ T : BeamcCore.Opt.ssa_sym.sym.Arena, A.nodes.val <+: T.nodes.val → A.overflow = false →
      x.1.val < T.nodes.val.length ∧
      BeamcProofs.CertCheck.LiveStep.ReachL (fun _ => False)
        (BeamcProofs.RouteB.Checker.MachInv.wArena T) x.1.val

theorem EntryMem.mono {A A' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps al x}
    (g : BeamcProofs.RouteB.Cut.Wexpand.Grows A A') (h : EntryMem A ps al x) : EntryMem A' ps al x := by
  obtain ⟨h8, j, u, off, c, hj, hal, hn, ha, hr⟩ := h
  have st : A'.overflow = false → A.overflow = false := fun ov => by
    cases e1 : A.overflow
    · rfl
    · rw [g.2 e1] at ov; cases ov
  refine ⟨h8, j, u, off, c, hj, hal, fun ov => ?_, fun ρ T hv hT ov => ha ρ T hv (g.1.trans hT) (st ov),
    fun T hT ov => hr T (g.1.trans hT) (st ov)⟩
  obtain ⟨h1, h2⟩ := hn (st ov)
  exact ⟨BeamcProofs.RouteB.Cut.Wexpand.prefix_get g.1 h1, BeamcProofs.RouteB.Cut.Wexpand.prefix_get g.1 h2⟩

theorem cast_u64_bv (off : U32) : (UScalar.cast .U64 off).bv = BitVec.ofNat 64 off.val := by
  have e : (UScalar.cast .U64 off).val = off.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  apply BitVec.eq_of_toNat_eq
  rw [UScalar.bv_toNat, e]
  show off.val = off.val % 2 ^ 64
  exact (Nat.mod_eq_of_lt (by scalar_tac)).symm

/-- **`loc_node` of a `ctx` word**: `Ctx + Imm off` (folded by `Arena::add`), 8 bytes wide. -/
theorem loc_node_ctx {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {off : U32}
    {o : Option (U32 × U8)}
    (h : certcheck_mach.path_check.loc_node ar (.CtxWord off) = ok (o, ar')) :
    BeamcProofs.RouteB.Cut.Wexpand.Grows ar ar' ∧ ∃ a c : U32, o = some (a, 8#u8) ∧
      (ar'.overflow = false → ar'.nodes.val[c.val]? = some .Ctx) ∧
      (∀ (ρ : Nat → BitVec 64) (T : BeamcCore.Opt.ssa_sym.sym.Arena),
        BeamcProofs.CertCheck.AddSound.SumVal ρ T → ar'.nodes.val <+: T.nodes.val →
        ar'.overflow = false → ρ a.val = ρ c.val + BitVec.ofNat 64 off.val) ∧
      ∀ T : BeamcCore.Opt.ssa_sym.sym.Arena, ar'.nodes.val <+: T.nodes.val → ar'.overflow = false →
        a.val < T.nodes.val.length ∧
        BeamcProofs.CertCheck.LiveStep.ReachL (fun _ => False)
          (BeamcProofs.RouteB.Checker.MachInv.wArena T) a.val := by
  unfold certcheck_mach.path_check.loc_node at h
  obtain ⟨⟨c, ar1⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨k, ar2⟩, hk, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨a, ar3⟩, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  injection e with e1 e2
  subst e1 e2
  change ok _ = ok _ at hi
  have ei := (Result.ok_injective hi).symm
  subst ei
  obtain ⟨p1, n1, s1⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hc
  obtain ⟨p2, s2⟩ := BeamcProofs.CertCheck.AddSound.imm_grow hk
  obtain ⟨p3, s3, -⟩ := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) ha
  have hkn : ar2.overflow = true ∨ ar2.nodes.val[k.val]? = some (.Imm (UScalar.cast .U64 off)) := by
    unfold ssa_sym.sym.Arena.imm at hk
    exact (BeamcProofs.CertCheck.ArenaOk.intern_ok hk).2.1
  refine ⟨⟨p1.trans (p2.trans p3), fun e => s3 (s2 (s1 e))⟩, a, c, rfl, fun ov => ?_,
    fun ρ T hv hT ov => ?_, fun T hT ov => ?_⟩
  · rcases n1 with o1 | n1
    · rw [s3 (s2 o1)] at ov; cases ov
    · exact BeamcProofs.RouteB.Cut.Wexpand.prefix_get (p2.trans p3) n1
  · have ov2 : ar2.overflow = false := by
      cases e2 : ar2.overflow
      · rfl
      · rw [s3 e2] at ov; cases ov
    rw [(BeamcProofs.CertCheck.AddSound.add_sound (ρ := ρ) ha).2.2 T hv hT ov,
      (BeamcProofs.CertCheck.AddSound.imm_node (ρ := ρ) hk (p3.trans hT) ov2 hv).1]
    simp only [BeamcProofs.CertCheck.AddSound.sgn, Bool.false_eq_true, ite_false]
    exact congrArg _ (cast_u64_bv off)
  · -- the address reaches no value node (`Ctx` / `Imm` leaves through `add`)
    let G : BeamcCore.Opt.ssa_sym.sym.Arena → U32 → Prop := fun T x =>
      x.val < T.nodes.val.length ∧ BeamcProofs.CertCheck.AddReach.RLG (fun _ => False) T x
    have cl : BeamcProofs.CertCheck.AddReach.Closed (fun _ => True) G :=
      { add := fun T _ id a b hn ha hb => ⟨(List.getElem?_eq_some_iff.mp hn).1,
          (BeamcProofs.CertCheck.AddReach.rl_closed (fun _ => False) (fun _ => True)).add T trivial id a b hn ha.2 hb.2⟩
        sub := fun T _ id a b hn ha hb => ⟨(List.getElem?_eq_some_iff.mp hn).1,
          (BeamcProofs.CertCheck.AddReach.rl_closed (fun _ => False) (fun _ => True)).sub T trivial id a b hn ha.2 hb.2⟩
        imm := fun T _ id c hn => ⟨(List.getElem?_eq_some_iff.mp hn).1,
          (BeamcProofs.CertCheck.AddReach.rl_closed (fun _ => False) (fun _ => True)).imm T trivial id c hn⟩ }
    have leafG : ∀ {T : BeamcCore.Opt.ssa_sym.sym.Arena} {x : U32} {n : BeamcCore.Opt.ssa_sym.sym.Node},
        T.nodes.val[x.val]? = some n →
        BeamcProofs.SsaSym.W.isValueNode (BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf n) = false →
        BeamcProofs.CertCheck.EvalStable.kidsW (BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf n) = [] →
        G T x ∧ ∀ t, BeamcProofs.CertCheck.Live.Reaches (BeamcProofs.RouteB.Checker.MachInv.wArena T) x.val t → t = x.val := by
      intro T x n hn nv nk
      have hw : (BeamcProofs.RouteB.Checker.MachInv.wArena T)[x.val]? =
          some (BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf n) := by
        simp [BeamcProofs.RouteB.Checker.MachInv.wArena, hn]
      refine ⟨⟨(List.getElem?_eq_some_iff.mp hn).1, BeamcProofs.CertCheck.LiveStep.reachL_leaf hw nv nk⟩,
        fun t ht => ?_⟩
      rcases Relation.ReflTransGen.cases_head ht with e | ⟨y, ⟨w', hw', -, kk, hk, -⟩, -⟩
      · exact e.symm
      · rw [hw] at hw'; cases hw'; rw [nk] at hk; cases hk
    have ov2 : ar2.overflow = false := by
      cases e2 : ar2.overflow
      · rfl
      · rw [s3 e2] at ov; cases ov
    have ov1 : ar1.overflow = false := by
      cases e1 : ar1.overflow
      · rfl
      · rw [s2 e1] at ov2; cases ov2
    have nc2 : ar2.nodes.val[c.val]? = some .Ctx := by
      rcases n1 with o1 | n1
      · rw [o1] at ov1; cases ov1
      · exact BeamcProofs.RouteB.Cut.Wexpand.prefix_get p2 n1
    have nk2 : ar2.nodes.val[k.val]? = some (.Imm (UScalar.cast .U64 off)) := by
      rcases hkn with o2 | n2
      · rw [o2] at ov2; cases ov2
      · exact n2
    have hr : ∀ t : U32, (BeamcProofs.CertCheck.Live.Reaches (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) c.val t.val ∨
        BeamcProofs.CertCheck.Live.Reaches (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) k.val t.val) →
        BeamcProofs.CertCheck.AddReach.Later (fun _ => True) G ar2 t := by
      intro t ht T _ hT _
      rcases ht with ht | ht
      · have e := (leafG nc2 (by rfl) (by rfl)).2 _ ht
        have et : t = c := by apply UScalar.eq_of_val_eq; exact e
        subst et
        exact (leafG (BeamcProofs.RouteB.Cut.Wexpand.prefix_get hT nc2) (by rfl) (by rfl)).1
      · have e := (leafG nk2 (by rfl) (by rfl)).2 _ ht
        have et : t = k := by apply UScalar.eq_of_val_eq; exact e
        subst et
        exact (leafG (BeamcProofs.RouteB.Cut.Wexpand.prefix_get hT nk2) (by rfl) (by rfl)).1
    exact (BeamcProofs.CertCheck.AddReach.add_reach cl hr ha).2 T trivial hT ov

/-- A register binding of the entry start state: the `Val u` node of a parameter whose argument
location is the register, or the register's own `Csr` node. -/
def EntryReg (A : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : List U32) (al : List BeamcCore.Opt.certfmt.MachLoc)
    (r x : Nat) : Prop :=
  (∃ (u : U32) (j : Nat) (r' : U32), ps[j]? = some u ∧ al[j]? = some (.Reg r') ∧ r'.val = r ∧
    A.nodes.val[x]? = some (.Val u)) ∨
  (∃ k : U8, k.val = r ∧ A.nodes.val[x]? = some (.Csr k))

theorem EntryReg.mono {A A' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps al r x}
    (p : A.nodes.val <+: A'.nodes.val) (h : EntryReg A ps al r x) : EntryReg A' ps al r x := by
  rcases h with ⟨u, j, r', h1, h2, h3, h4⟩ | ⟨k, h1, h2⟩
  · exact Or.inl ⟨u, j, r', h1, h2, h3, BeamcProofs.RouteB.Cut.Wexpand.prefix_get p h4⟩
  · exact Or.inr ⟨k, h1, BeamcProofs.RouteB.Cut.Wexpand.prefix_get p h2⟩

/-- **`start_term`** (R3 `37a234b7`): the arena grows, only `terms` changes, and a pushed term is
the `Val u` node of the location's `Val u` meaning (without overflow). -/
theorem start_term_spec {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {mng : BeamcCore.Opt.certfmt.LocMeaning} {st st' : certcheck_mach.MState}
    (h : certcheck_mach.path_check.start_term ar f mng st = ok (ar', st')) :
    Grows ar ar' ∧ st' = { st with terms := st'.terms } ∧
      ∀ t ∈ st'.terms.val, t ∈ st.terms.val ∨
        ∃ lane u, mng = .Val lane (.Val u) ∧ f.val_types.val[u.val]? = some BeamcCore.Opt.ssa.ValType.Term ∧
          (ar'.overflow = false → ar'.nodes.val[t.val]? = some (.Val u)) := by
  unfold certcheck_mach.path_check.start_term at h
  have same : ar' = ar ∧ st' = st → Grows ar ar' ∧ st' = { st with terms := st'.terms } ∧
      ∀ t ∈ st'.terms.val, t ∈ st.terms.val ∨
        ∃ lane u, mng = .Val lane (.Val u) ∧ f.val_types.val[u.val]? = some BeamcCore.Opt.ssa.ValType.Term ∧
          (ar'.overflow = false → ar'.nodes.val[t.val]? = some (.Val u)) := by
    rintro ⟨rfl, rfl⟩; exact ⟨Grows.refl _, rfl, fun t ht => Or.inl ht⟩
  cases mng with
  | EntryWord _ => ok_inj h; exact same ⟨h.1.symm, h.2.symm⟩
  | Val lane ve =>
    cases ve with
    | Val u =>
      try dsimp only at h
      obtain ⟨ui, hui, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨vt, hvt, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b, hbe, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · rename_i hbt
          have hty : f.val_types.val[u.val]? = some BeamcCore.Opt.ssa.ValType.Term := by
            have e := Result.ok_injective hui
            have hv : ui.val = u.val := by rw [← e]; scalar_tac
            obtain ⟨hi, hvt'⟩ := vidx_ok _ _ _ hvt
            rw [← hv, List.getElem?_eq_getElem hi]
            congr 1
            subst hvt'
            unfold ssa.ValType.Insts.CoreCmpPartialEqValType.eq at hbe
            have hbe' := Result.ok_injective hbe
            subst hbt
            revert hbe'
            cases f.val_types.val[ui.val] <;>
              simp [read_discriminant, BeamcCore.Opt.ssa.ValType.read_discriminant] <;> decide
          obtain ⟨⟨x, ar1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
          try dsimp only at h
          unfold ssa_sym.sym.Arena.val at hx
          obtain ⟨p1, n1, s1⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hx
          obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · ok_inj h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨⟨p1, s1⟩, rfl, fun t ht => Or.inl ht⟩
          · obtain ⟨v, hpush, h⟩ := (bind_eq_ok _ _ _).mp h
            ok_inj h; obtain ⟨rfl, rfl⟩ := h
            refine ⟨⟨p1, s1⟩, rfl, fun t ht => ?_⟩
            dsimp only at ht
            rw [push_ok _ _ _ hpush] at ht
            rcases List.mem_append.mp ht with ht | ht
            · exact Or.inl ht
            · simp at ht; subst ht
              right
              refine ⟨lane, u, rfl, hty, fun ov => ?_⟩
              rcases n1 with o | n1
              · rw [o] at ov; cases ov
              · exact n1
        · ok_inj h; exact same ⟨h.1.symm, h.2.symm⟩
      · ok_inj h; exact same ⟨h.1.symm, h.2.symm⟩
    | _ => ok_inj h; exact same ⟨h.1.symm, h.2.symm⟩

/-- The start terms name parameters' `Val` nodes (without overflow). -/
def TermsP (f : BeamcCore.Opt.ssa.SsaFunction) (ps : List U32) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (st : certcheck_mach.MState) : Prop :=
  ∀ t ∈ st.terms.val, ∃ u : U32, (∃ j : Nat, ps[j]? = some u) ∧
    f.val_types.val[u.val]? = some BeamcCore.Opt.ssa.ValType.Term ∧
    (ar.overflow = false → ar.nodes.val[t.val]? = some (.Val u))

/-- **One entry location** (`start_loc`): the arena grows, only the register table and the terms
change, a new binding is an `EntryReg` and a new term a parameter's `Val` node (without
overflow). -/
theorem start_loc_entry {ps : List U32} {al : List BeamcCore.Opt.certfmt.MachLoc}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {e : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning} {st st' : certcheck_mach.MState}
    {work work' : U64} {code : U8} {alive : Slice U32}
    (he : EntryLocR ps al e) (hs : Sorted st.regs.val)
    (h : certcheck_mach.path_check.start_loc ar f e st alive work = ok (code, ar', st', work')) :
    Grows ar ar' ∧ Sorted st'.regs.val ∧
      st' = { st with regs := st'.regs, terms := st'.terms, mem := st'.mem } ∧
      (∀ r x, RegHolds st' r x → RegHolds st r x ∨ (ar'.overflow = false → EntryReg ar' ps al r x)) ∧
      (∀ t ∈ st'.terms.val, t ∈ st.terms.val ∨ ∃ u : U32, (∃ j : Nat, ps[j]? = some u) ∧
        f.val_types.val[u.val]? = some BeamcCore.Opt.ssa.ValType.Term ∧
        (ar'.overflow = false → ar'.nodes.val[t.val]? = some (.Val u))) ∧
      (∀ x ∈ st'.mem.val, x ∈ st.mem.val ∨ EntryMem ar' ps al x) := by
  obtain ⟨l, mng⟩ := e
  rcases he with ⟨lane, u, he2, j, r, hj, hal, he1⟩ | ⟨reg, he2, he1, hreg⟩ |
    ⟨lane, u, he2, j, off, hj, hal, he1⟩
  · try dsimp only at he1 he2; subst he1 he2
    unfold certcheck_mach.path_check.start_loc at h
    try dsimp only at h
    obtain ⟨⟨v, ar1⟩, hmn, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [certcheck_mach.path_check.meaning_node, certcheck_mach.path_check.val_expr,
      ssa_sym.sym.Arena.val] at hmn
    obtain ⟨p1, n1, s1⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hmn
    change (if v = ssa_sym.sym.NONE then _ else _) = _ at h
    split at h
    · ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h
      exact ⟨⟨p1, s1⟩, hs, rfl, fun _ _ hx => Or.inl hx, fun t ht => Or.inl ht, fun x hx => Or.inl hx⟩
    · obtain ⟨lits0, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work1, w⟩, hwx, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at hwx
      change Std.bind (certcheck_word.wexpand _ _ _ _ _ _) _ = _ at hwx
      obtain ⟨⟨w1, ar3, work2⟩, hwe, hwx⟩ := (bind_eq_ok _ _ _).mp hwx
      change ok _ = ok _ at hwx
      ok_inj hwx; obtain ⟨rfl, rfl, rfl⟩ := hwx
      have g2 := (wexpand_sound_of (Good := ValSelf) (fun _ _ _ _ g v => valSelf_mono g v)
        (rowSound_valSelf _ _ _) hwe).1
      have g12 := (show Grows ar ar1 from ⟨p1, s1⟩).trans g2
      change (if _ = ssa_sym.sym.NONE then _ else _) = _ at h
      split at h
      · ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h
        exact ⟨g12, hs, rfl, fun _ _ hx => Or.inl hx, fun t ht => Or.inl ht, fun x hx => Or.inl hx⟩
      · rename_i hw
        obtain ⟨⟨ar4, st4⟩, hst, h⟩ := (bind_eq_ok _ _ _).mp h
        try dsimp only at h
        obtain ⟨g4, frm4, terms4⟩ := start_term_spec hst
        change (Std.bind (certcheck_mach.reg_set _ _ _) _) = _ at h
        obtain ⟨st1, hset, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h
        have hs4 : Sorted st4.regs.val := by rw [frm4]; exact hs
        obtain ⟨srt, frm, holds⟩ := reg_set_spec hs4 hset
        have g124 := g12.trans g4
        have ovm : ar4.overflow = false → ar1.overflow = false := fun ov => by
          cases e1 : ar1.overflow
          · rfl
          · rw [(g2.trans g4).2 e1] at ov; cases ov
        refine ⟨g124, srt, ?_, fun r' x hx => ?_, fun t ht => ?_, fun x hx => Or.inl ?_⟩
        · have hm4 : st4.mem = st.mem := by rw [frm4]
          rw [frm]; conv_lhs => rw [frm4]
          all_goals simp only [hm4]
        · have hx' : RegHolds st1 r' x := hx
          rcases (holds r' x).mp hx' with ⟨rfl, rfl⟩ | ⟨-, hx⟩
          · right; intro ov
            have ov1 := ovm ov
            rcases n1 with o | n1
            · rw [o] at ov1; cases ov1
            obtain ⟨hwv, -⟩ := wexpand_val hwe n1 hw
            subst hwv
            exact Or.inl ⟨u, j, r, hj, hal, rfl,
              BeamcProofs.RouteB.Cut.Wexpand.prefix_get (g2.trans g4).1 n1⟩
          · left
            have e : st4.regs = st.regs := by rw [frm4]
            obtain ⟨en, hen, h1, h2⟩ := hx
            exact ⟨en, e ▸ hen, h1, h2⟩
        · have ht4 : t ∈ st4.terms.val := by rw [frm] at ht; exact ht
          rcases terms4 t ht4 with ht | ht
          · exact Or.inl ht
          · right
            obtain ⟨lane', u', he, hty, hn⟩ := ht
            cases he
            exact ⟨u, ⟨j, hj⟩, hty, hn⟩
        · rw [frm] at hx; rw [frm4] at hx; exact hx
  · try dsimp only at he1 he2; subst he1 he2
    unfold certcheck_mach.path_check.start_loc at h
    try dsimp only at h
    obtain ⟨⟨v, ar1⟩, hmn, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [certcheck_mach.path_check.meaning_node] at hmn
    obtain ⟨c8, hc8, hmn⟩ := (bind_eq_ok _ _ _).mp hmn
    have hc := BeamcProofs.CertCheck.LeafDecode.cast8_val hc8 hreg
    obtain ⟨p1, n1, s1⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hmn
    change (if v = ssa_sym.sym.NONE then _ else _) = _ at h
    split at h
    · ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h
      exact ⟨⟨p1, s1⟩, hs, rfl, fun _ _ hx => Or.inl hx, fun t ht => Or.inl ht, fun x hx => Or.inl hx⟩
    · obtain ⟨lits0, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work1, w⟩, hwx, h⟩ := (bind_eq_ok _ _ _).mp h
      change ok _ = ok _ at hwx
      ok_inj hwx; obtain ⟨rfl, rfl, rfl⟩ := hwx
      change (if _ = ssa_sym.sym.NONE then _ else _) = _ at h
      split at h
      · ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h
        exact ⟨⟨p1, s1⟩, hs, rfl, fun _ _ hx => Or.inl hx, fun t ht => Or.inl ht, fun x hx => Or.inl hx⟩
      · obtain ⟨⟨ar4, st4⟩, hst, h⟩ := (bind_eq_ok _ _ _).mp h
        try dsimp only at h
        unfold certcheck_mach.path_check.start_term at hst
        ok_inj hst; obtain ⟨rfl, rfl⟩ := hst
        change (Std.bind (certcheck_mach.reg_set _ _ _) _) = _ at h
        obtain ⟨st1, hset, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h
        obtain ⟨srt, frm, holds⟩ := reg_set_spec hs hset
        refine ⟨⟨p1, s1⟩, srt, ?_, fun r' x hx => ?_, fun t ht => ?_, fun x hx => Or.inl ?_⟩
        · rw [frm]
        · rcases (holds r' x).mp hx with ⟨rfl, rfl⟩ | ⟨-, hx⟩
          · right; intro ov
            rcases n1 with o | n1
            · rw [o] at ov; cases ov
            exact Or.inr ⟨c8, hc, n1⟩
          · exact Or.inl hx
        · left; rw [frm] at ht; exact ht
        · rw [frm] at hx; exact hx
  · -- `Val(param j)` at `CtxWord off`: one start fact `([ctx + off], 8, Val u)`
    try dsimp only at he1 he2; subst he1 he2
    unfold certcheck_mach.path_check.start_loc at h
    try dsimp only at h
    obtain ⟨⟨v, ar1⟩, hmn, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [certcheck_mach.path_check.meaning_node, certcheck_mach.path_check.val_expr,
      ssa_sym.sym.Arena.val] at hmn
    obtain ⟨p1, n1, s1⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hmn
    change (if v = ssa_sym.sym.NONE then _ else _) = _ at h
    split at h
    · ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h
      exact ⟨⟨p1, s1⟩, hs, rfl, fun _ _ hx => Or.inl hx, fun t ht => Or.inl ht, fun x hx => Or.inl hx⟩
    · obtain ⟨lits0, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work1, w⟩, hwx, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at hwx
      change Std.bind (certcheck_word.wexpand _ _ _ _ _ _) _ = _ at hwx
      obtain ⟨⟨w1, ar3, work2⟩, hwe, hwx⟩ := (bind_eq_ok _ _ _).mp hwx
      change ok _ = ok _ at hwx
      ok_inj hwx; obtain ⟨rfl, rfl, rfl⟩ := hwx
      have g2 := (wexpand_sound_of (Good := ValSelf) (fun _ _ _ _ g v => valSelf_mono g v)
        (rowSound_valSelf _ _ _) hwe).1
      have g12 := (show Grows ar ar1 from ⟨p1, s1⟩).trans g2
      change (if _ = ssa_sym.sym.NONE then _ else _) = _ at h
      split at h
      · ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h
        exact ⟨g12, hs, rfl, fun _ _ hx => Or.inl hx, fun t ht => Or.inl ht, fun x hx => Or.inl hx⟩
      · rename_i hw
        obtain ⟨⟨ar4, st4⟩, hst, h⟩ := (bind_eq_ok _ _ _).mp h
        try dsimp only at h
        obtain ⟨g4, frm4, terms4⟩ := start_term_spec hst
        obtain ⟨⟨o, ar5⟩, hln, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨g5, a, c, rfl, hcn, haddr, hreach⟩ := loc_node_ctx hln
        try dsimp only at h
        obtain ⟨v1, hpush, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h
        have hv1 := push_ok _ _ _ hpush
        have g1245 := (g12.trans g4).trans g5
        have ovm : ar5.overflow = false → ar1.overflow = false := fun ov => by
          cases e1 : ar1.overflow
          · rfl
          · rw [((g2.trans g4).trans g5).2 e1] at ov; cases ov
        refine ⟨g1245, ?_, ?_, fun r' x hx => ?_, fun t ht => ?_, fun x hx => ?_⟩
        · show Sorted st4.regs.val
          rw [frm4]; exact hs
        · have hr4 : st4.regs = st.regs := by rw [frm4]
          show { st4 with mem := v1 } = _
          conv_lhs => rw [frm4]
          all_goals simp only [hr4]
        · left
          have e : st4.regs = st.regs := by rw [frm4]
          obtain ⟨en, hen, h1, h2⟩ := hx
          exact ⟨en, by rw [← e]; exact hen, h1, h2⟩
        · rcases terms4 t ht with ht | ht
          · exact Or.inl ht
          · right
            obtain ⟨lane', u', he, hty, hn⟩ := ht
            cases he
            exact ⟨u, ⟨j, hj⟩, hty, fun ov => BeamcProofs.RouteB.Cut.Wexpand.prefix_get g5.1 (hn (by
              cases e4 : ar4.overflow
              · rfl
              · rw [g5.2 e4] at ov; cases ov))⟩
        · change x ∈ v1.val at hx
          rw [hv1] at hx
          rcases List.mem_append.mp hx with hx | hx
          · left; rw [frm4] at hx; exact hx
          · right
            simp only [List.mem_singleton] at hx
            subst hx
            refine ⟨rfl, j, u, off, c, hj, hal, fun ov => ⟨?_, hcn ov⟩, haddr, hreach⟩
            have ov1 := ovm ov
            rcases n1 with o1 | n1
            · rw [o1] at ov1; cases ov1
            obtain ⟨hwv, -⟩ := wexpand_val hwe n1 hw
            subst hwv
            exact BeamcProofs.RouteB.Cut.Wexpand.prefix_get ((g2.trans g4).trans g5).1 n1

/-- The start-contract loop's invariant from start state `st0`. -/
def LoopInv (f : BeamcCore.Opt.ssa.SsaFunction) (ps : List U32) (al : List BeamcCore.Opt.certfmt.MachLoc) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (st0 : certcheck_mach.MState) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (st : certcheck_mach.MState) : Prop :=
  Grows ar0 ar ∧ Sorted st.regs.val ∧
    st = { st0 with regs := st.regs, terms := st.terms, mem := st.mem } ∧
    (∀ r x, RegHolds st r x → ar.overflow = false → EntryReg ar ps al r x) ∧ TermsP f ps ar st ∧
    (∀ x ∈ st.mem.val, x ∈ st0.mem.val ∨ EntryMem ar ps al x)

theorem LoopInv.step {f ps al ar0 st0 ar st ar' st'} (h : LoopInv f ps al ar0 st0 ar st)
    (g : Grows ar ar') (srt : Sorted st'.regs.val)
    (frm : st' = { st with regs := st'.regs, terms := st'.terms, mem := st'.mem })
    (hr : ∀ r x, RegHolds st' r x → RegHolds st r x ∨
      (ar'.overflow = false → EntryReg ar' ps al r x))
    (ht : ∀ t ∈ st'.terms.val, t ∈ st.terms.val ∨ ∃ u : U32, (∃ j : Nat, ps[j]? = some u) ∧
        f.val_types.val[u.val]? = some BeamcCore.Opt.ssa.ValType.Term ∧
        (ar'.overflow = false → ar'.nodes.val[t.val]? = some (.Val u)))
    (hm : ∀ x ∈ st'.mem.val, x ∈ st.mem.val ∨ EntryMem ar' ps al x) :
    LoopInv f ps al ar0 st0 ar' st' := by
  obtain ⟨g0, -, frm0, inv, tinv, minv⟩ := h
  have ovm : ar'.overflow = false → ar.overflow = false := fun ov => by
    cases e1 : ar.overflow
    · rfl
    · rw [g.2 e1] at ov; cases ov
  refine ⟨g0.trans g, srt, ?_, fun r x hx ov => ?_, fun t htm => ?_, fun x hx => ?_⟩
  · rw [frm]; conv_lhs => rw [frm0]
  · rcases hr r x hx with hx | e
    · exact (inv r x hx (ovm ov)).mono g.1
    · exact e ov
  · rcases ht t htm with htm | e
    · obtain ⟨u, hj, hty, hn⟩ := tinv t htm
      exact ⟨u, hj, hty, fun ov => BeamcProofs.RouteB.Cut.Wexpand.prefix_get g.1 (hn (ovm ov))⟩
    · exact e
  · rcases hm x hx with hx | e
    · rcases minv x hx with hx | e
      · exact Or.inl hx
      · exact Or.inr (e.mono g)
    · exact Or.inr e

/-- `start_val` of an entry location only grows the arena. -/
theorem start_val_entry_grows {ps : List U32} {al : List BeamcCore.Opt.certfmt.MachLoc}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {e : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning} {v : U32}
    (he : EntryLocR ps al e) (h : certcheck_mach.path_check.start_val ar f e.2 = ok (v, ar')) :
    Grows ar ar' := by
  rcases he with ⟨lane, u, he2, -⟩ | ⟨reg, he2, -⟩ | ⟨lane, u, he2, -⟩
  · rw [he2] at h
    simp only [certcheck_mach.path_check.start_val, certcheck_mach.path_check.val_expr,
      ssa_sym.sym.Arena.val] at h
    obtain ⟨p1, -, s1⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok h
    exact ⟨p1, s1⟩
  · rw [he2] at h
    simp only [certcheck_mach.path_check.start_val] at h
    ok_inj h; obtain ⟨-, rfl⟩ := h; exact Grows.refl _
  · rw [he2] at h
    simp only [certcheck_mach.path_check.start_val, certcheck_mach.path_check.val_expr,
      ssa_sym.sym.Arena.val] at h
    obtain ⟨p1, -, s1⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok h
    exact ⟨p1, s1⟩

/-- **`start_alive` at the entry only grows the arena** (WORD-ALIVE, #1818: the start contract's
leaves, interned as `start_loc` interns them). -/
theorem start_alive_entry_grows {ps : List U32} {al : List BeamcCore.Opt.certfmt.MachLoc}
    {f : BeamcCore.Opt.ssa.SsaFunction} {k : BeamcCore.Opt.certfmt.ContractExt}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {out : alloc.vec.Vec U32}
    (hk : ∀ x ∈ k.mach_locs.val, EntryLocR ps al x)
    (h : certcheck_mach.path_check.start_alive ar f k = ok (out, ar')) : Grows ar ar' := by
  simp only [certcheck_mach.path_check.start_alive] at h
  unfold certcheck_mach.path_check.start_alive_loop at h
  refine loop_success _ (fun x => Grows ar x.1) (fun y => Grows ar y.2) ?_ ?_ _ _ (Grows.refl _) h
  · rintro ⟨ar1, out1, j⟩ x' inv step
    unfold certcheck_mach.path_check.start_alive_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨pr, hp, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨v, ar2⟩, hv, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨out2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step; subst step
      obtain ⟨hl, hp'⟩ := vidx_ok _ _ _ hp
      have hpm : pr ∈ k.mach_locs.val := by rw [hp']; exact List.getElem_mem hl
      exact inv.trans (start_val_entry_grows (hk pr hpm) hv)
    · ok_inj step
  · rintro ⟨ar1, out1, j⟩ y inv step
    unfold certcheck_mach.path_check.start_alive_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
    · ok_inj step; subst step; exact inv

/-- **The start-contract loop at the entry** (`path_loop0`, R3 `207ee2fa`): from a state with no
registers and no terms, the arena grows, only the register table and the terms change, every
binding is an `EntryReg` and every term a parameter's `Val` node (without overflow). -/
theorem path_loop0_entry {ps : List U32} {al : List BeamcCore.Opt.certfmt.MachLoc}
    {f : BeamcCore.Opt.ssa.SsaFunction} {k : BeamcCore.Opt.certfmt.ContractExt} {ar0 work st0 alive0 code i3 res}
    (hk : ∀ x ∈ k.mach_locs.val, EntryLocR ps al x) (h0 : st0.regs.val = [])
    (ht0 : st0.terms.val = [])
    (h : certcheck_mach.path_check.path_loop0 ar0 f work k st0 alive0 code i3 = ok res) :
    LoopInv f ps al ar0 st0 res.1 res.2.2.2.2.2.2.2.2.2.1 := by
  unfold certcheck_mach.path_check.path_loop0 at h
  refine loop_success _ (fun x => LoopInv f ps al ar0 st0 x.1 x.2.2.1)
    (fun y => LoopInv f ps al ar0 st0 y.1 y.2.2.2.2.2.2.2.2.2.1) ?_ ?_ _ _ ?_ h
  · rintro ⟨ar1, w1, st1, c1, j⟩ x' inv step
    unfold certcheck_mach.path_check.path_loop0.body at step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨p, hp, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨code2, ar2, st2, w2⟩, hsl, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        ok_inj step; subst step
        obtain ⟨hl, hp'⟩ := vidx_ok _ _ _ hp
        have hpm : p ∈ k.mach_locs.val := by rw [hp']; exact List.getElem_mem hl
        obtain ⟨g, srt, frm, hr, ht, hm⟩ := start_loc_entry (hk p hpm) inv.2.1 hsl
        exact inv.step g srt frm hr ht hm
      · ok_inj step
    · ok_inj step
  · rintro ⟨ar1, w1, st1, c1, j⟩ y inv step
    unfold certcheck_mach.path_check.path_loop0.body at step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨p, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        ok_inj step
      · ok_inj step; subst step; exact inv
    · ok_inj step; subst step; exact inv
  · refine ⟨Grows.refl _, by simp [h0, Sorted], rfl, fun r x hx => ?_, fun t ht => ?_,
      fun x hx => Or.inl hx⟩
    · obtain ⟨e, he, -⟩ := hx
      simp [h0] at he
    · simp [ht0] at ht

end BeamcProofs.CertCheck.BootEntry

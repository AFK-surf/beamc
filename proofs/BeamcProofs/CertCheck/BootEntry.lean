import BeamcProofs.CertCheck.BootStart
import BeamcProofs.CertCheck.PathRank
import BeamcProofs.CertCheck.RegFile
import BeamcProofs.CertCheck.ArenaOk
import BeamcProofs.RouteB.Checker.WexpandRows

/-!
# Boot: the entry cut's start registers (rule 12, `start_sound`, P3)

At the entry cut `entry_ok` accepts only two meanings: `Val(param j)` at `abi.arg_locs[j]` and
`EntryWord`. So the start-contract loop (`path_loop1`) binds, in each register, either the
`Val u` node of an entry parameter whose argument location is that register, or a `Csr` node.

* `entry_ok_spec`: what `entry_ok` accepts, per entry location.
* `wexpand_val`: `wexpand` returns a `Val` node itself (`row`'s `Val` arm).
* `path_loop1_entry`: the start-contract loop changes only the register table, and every binding
  is an `EntryReg`.

Two named premises (P1 12-15 22:09): `EntryWordAtReg` (an `EntryWord reg` sits in `Reg reg`, a
register below 256; R3 makes `entry_ok` check it) and `ArgsInRegs` (the ABI's argument locations
are registers; an instance property of the `Abi`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BootEntry

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds)
open BeamcProofs.CertCheck.RegFile (Sorted reg_set_spec)

/-! ## `entry_ok` -/

theorem machLoc_eq_true {a b : certfmt.MachLoc}
    (h : certfmt.MachLoc.Insts.CoreCmpPartialEqMachLoc.eq a b = ok true) : a = b := by
  unfold certfmt.MachLoc.Insts.CoreCmpPartialEqMachLoc.eq at h
  cases a <;> cases b <;>
    simp_all [read_discriminant, certfmt.MachLoc.read_discriminant, core.cmp.impls.PartialEqU32.eq, core.cmp.impls.PartialEqI32.eq,
      lift]

/-- The parameter search: a `true` result names a parameter `u` whose argument location is `l`. -/
theorem entry_inner {v : alloc.vec.Vec certfmt.MachLoc} {ps : alloc.vec.Vec U32}
    {l : certfmt.MachLoc} {u : U32} {j : Usize} {r : Bool}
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
location is this one, or an `EntryWord`. -/
def EntryLoc (ps : List U32) (al : List certfmt.MachLoc)
    (e : certfmt.MachLoc × certfmt.LocMeaning) : Prop :=
  (∃ lane u, e.2 = .Val lane (.Val u) ∧ ∃ j : Nat, ps[j]? = some u ∧ al[j]? = some e.1) ∨
    ∃ reg, e.2 = .EntryWord reg

/-- **`entry_ok`**: every entry location is an `EntryLoc`. -/
theorem entry_ok_spec {f : BeamcCore.Opt.ssa.SsaFunction} {k : certfmt.ContractExt}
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
          obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
          ok_inj step
          obtain ⟨rfl, rfl⟩ := step
          exact next (fun _ => Or.inr ⟨reg, rfl⟩) (BeamcProofs.Ssa.add1_ok _ _ hi2) (fun _ => hok1)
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

theorem rowSound_valSelf (lits : certcheck_word.Lits) (epoch : U32) :
    RowSound lits epoch ValSelf := by
  intro ar memo top r ar' h
  have gr := row_grows h
  refine ⟨gr, fun _ _ _ => ?_⟩
  unfold certcheck_word.row at h
  obtain ⟨n1, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hg' := BeamcProofs.CertCheck.ArenaOk.get_ok hg
  have hlt : top.val < ar.nodes.val.length := (List.getElem?_eq_some_iff.mp hg').1
  refine ⟨lt_of_lt_of_le hlt gr.1.length_le, fun k hk => ?_⟩
  have e := BeamcProofs.RouteB.Cut.Wexpand.prefix_get gr.1 hg'
  rw [hk] at e
  cases e
  try dsimp only at h
  ok_inj h
  exact h.1.symm

/-- **`wexpand` of a `Val` node** returns the node itself (when it returns a node). -/
theorem wexpand_val {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {lits : certcheck_word.Lits}
    {x w ep : U32} {work work' : U64} {k : U32}
    (h : certcheck_word.wexpand ar lits x ep work = ok (w, ar', work'))
    (hx : ar.nodes.val[x.val]? = some (.Val k)) (hw : w ≠ ssa_sym.sym.NONE) :
    w = x ∧ Grows ar ar' := by
  obtain ⟨g, hg⟩ := wexpand_sound_of (Good := ValSelf) (fun _ _ _ _ g v => valSelf_mono g v)
    (rowSound_valSelf _ _) h
  exact ⟨(hg hw).2 k (BeamcProofs.RouteB.Cut.Wexpand.prefix_get g.1 hx), g⟩

/-! ## The start-contract loop at the entry -/

/-- An entry location with its premises: `Val(param j)` in the register `abi.arg_locs[j]`
(`ArgsInRegs`), or `EntryWord reg` in `Reg reg`, a register below 256 (`EntryWordAtReg`). -/
def EntryLocR (ps : List U32) (al : List certfmt.MachLoc)
    (e : certfmt.MachLoc × certfmt.LocMeaning) : Prop :=
  (∃ lane u, e.2 = .Val lane (.Val u) ∧ ∃ (j : Nat) (r : U32), ps[j]? = some u ∧ al[j]? = some (.Reg r) ∧
    e.1 = .Reg r) ∨
  (∃ reg : U32, e.2 = .EntryWord reg ∧ e.1 = .Reg reg ∧ reg.val < 256)

/-- **`ArgsInRegs`** (named premise, an instance property of the `Abi`): every argument location
is a register. -/
def ArgsInRegs (abi : certcheck_mach.path_check.Abi) : Prop :=
  ∀ l ∈ abi.arg_locs.val, ∃ r, l = .Reg r

/-- **`EntryWordAtReg`** (named premise until R3's `entry_ok` checks it, P1 12-15 22:09): an
entry `EntryWord reg` sits in `Reg reg`, a register below 256 (its `Csr` node is
`Csr (reg as u8)`). -/
def EntryWordAtReg (k : certfmt.ContractExt) : Prop :=
  ∀ l reg, (l, certfmt.LocMeaning.EntryWord reg) ∈ k.mach_locs.val → l = .Reg reg ∧ reg.val < 256

theorem entryLocR_of {ps : List U32} {abi : certcheck_mach.path_check.Abi}
    {k : certfmt.ContractExt} (ar : ArgsInRegs abi) (ew : EntryWordAtReg k)
    {e : certfmt.MachLoc × certfmt.LocMeaning} (he : e ∈ k.mach_locs.val)
    (h : EntryLoc ps abi.arg_locs.val e) : EntryLocR ps abi.arg_locs.val e := by
  obtain ⟨l, mng⟩ := e
  rcases h with ⟨lane, u, h2, j, hj, hal⟩ | ⟨reg, h2⟩
  · obtain ⟨r, rfl⟩ := ar l (List.mem_of_getElem? hal)
    exact Or.inl ⟨lane, u, h2, j, r, hj, hal, rfl⟩
  · try dsimp only at h2; subst h2
    obtain ⟨e1, e2⟩ := ew l reg he
    exact Or.inr ⟨reg, rfl, e1, e2⟩

/-- A register binding of the entry start state: the `Val u` node of a parameter whose argument
location is the register, or the register's own `Csr` node. -/
def EntryReg (A : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : List U32) (al : List certfmt.MachLoc)
    (r x : Nat) : Prop :=
  (∃ (u : U32) (j : Nat) (r' : U32), ps[j]? = some u ∧ al[j]? = some (.Reg r') ∧ r'.val = r ∧
    A.nodes.val[x]? = some (.Val u)) ∨
  (∃ k : U8, k.val = r ∧ A.nodes.val[x]? = some (.Csr k))

theorem EntryReg.mono {A A' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps al r x}
    (p : A.nodes.val <+: A'.nodes.val) (h : EntryReg A ps al r x) : EntryReg A' ps al r x := by
  rcases h with ⟨u, j, r', h1, h2, h3, h4⟩ | ⟨k, h1, h2⟩
  · exact Or.inl ⟨u, j, r', h1, h2, h3, BeamcProofs.RouteB.Cut.Wexpand.prefix_get p h4⟩
  · exact Or.inr ⟨k, h1, BeamcProofs.RouteB.Cut.Wexpand.prefix_get p h2⟩

/-- **One entry location** (`start_loc`): the arena grows, only the register table changes, and a
new binding is an `EntryReg` (without overflow). -/
theorem start_loc_entry {ps : List U32} {al : List certfmt.MachLoc}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {e : certfmt.MachLoc × certfmt.LocMeaning} {st st' : certcheck_mach.MState}
    {work work' : U64} {code : U8}
    (he : EntryLocR ps al e) (hs : Sorted st.regs.val)
    (h : certcheck_mach.path_check.start_loc ar f e st work = ok (code, ar', st', work')) :
    Grows ar ar' ∧ Sorted st'.regs.val ∧ st' = { st with regs := st'.regs } ∧
      ∀ r x, RegHolds st' r x → RegHolds st r x ∨ (ar'.overflow = false → EntryReg ar' ps al r x) := by
  obtain ⟨l, mng⟩ := e
  rcases he with ⟨lane, u, he2, j, r, hj, hal, he1⟩ | ⟨reg, he2, he1, hreg⟩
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
      exact ⟨⟨p1, s1⟩, hs, rfl, fun _ _ hx => Or.inl hx⟩
    · obtain ⟨lits0, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work1, w⟩, hwx, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at hwx
      change Std.bind (certcheck_word.wexpand _ _ _ _ _) _ = _ at hwx
      obtain ⟨⟨w1, ar3, work2⟩, hwe, hwx⟩ := (bind_eq_ok _ _ _).mp hwx
      change ok _ = ok _ at hwx
      ok_inj hwx; obtain ⟨rfl, rfl, rfl⟩ := hwx
      have g2 := (wexpand_sound_of (Good := ValSelf) (fun _ _ _ _ g v => valSelf_mono g v)
        (rowSound_valSelf _ _) hwe).1
      have g12 := (show Grows ar ar1 from ⟨p1, s1⟩).trans g2
      change (if _ = ssa_sym.sym.NONE then _ else _) = _ at h
      split at h
      · ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h
        exact ⟨g12, hs, rfl, fun _ _ hx => Or.inl hx⟩
      · rename_i hw
        change (Std.bind (certcheck_mach.reg_set _ _ _) _) = _ at h
        obtain ⟨st1, hset, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h
        obtain ⟨srt, frm, holds⟩ := reg_set_spec hs hset
        refine ⟨g12, srt, frm, fun r' x hx => ?_⟩
        rcases (holds r' x).mp hx with ⟨rfl, rfl⟩ | ⟨-, hx⟩
        · right; intro ov
          have ov1 : ar1.overflow = false := by
            cases e1 : ar1.overflow
            · rfl
            · rw [g2.2 e1] at ov; cases ov
          rcases n1 with o | n1
          · rw [o] at ov1; cases ov1
          obtain ⟨hwv, -⟩ := wexpand_val hwe n1 hw
          subst hwv
          exact Or.inl ⟨u, j, r, hj, hal, rfl, BeamcProofs.RouteB.Cut.Wexpand.prefix_get g2.1 n1⟩
        · exact Or.inl hx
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
      exact ⟨⟨p1, s1⟩, hs, rfl, fun _ _ hx => Or.inl hx⟩
    · obtain ⟨lits0, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar2, work1, w⟩, hwx, h⟩ := (bind_eq_ok _ _ _).mp h
      change ok _ = ok _ at hwx
      ok_inj hwx; obtain ⟨rfl, rfl, rfl⟩ := hwx
      change (if _ = ssa_sym.sym.NONE then _ else _) = _ at h
      split at h
      · ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h
        exact ⟨⟨p1, s1⟩, hs, rfl, fun _ _ hx => Or.inl hx⟩
      · change (Std.bind (certcheck_mach.reg_set _ _ _) _) = _ at h
        obtain ⟨st1, hset, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h; obtain ⟨-, rfl, rfl, -⟩ := h
        obtain ⟨srt, frm, holds⟩ := reg_set_spec hs hset
        refine ⟨⟨p1, s1⟩, srt, frm, fun r' x hx => ?_⟩
        rcases (holds r' x).mp hx with ⟨rfl, rfl⟩ | ⟨-, hx⟩
        · right; intro ov
          rcases n1 with o | n1
          · rw [o] at ov; cases ov
          exact Or.inr ⟨c8, hc, n1⟩
        · exact Or.inl hx

/-- The start-contract loop's invariant from start state `st0`. -/
def LoopInv (ps : List U32) (al : List certfmt.MachLoc) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (st0 : certcheck_mach.MState) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (st : certcheck_mach.MState) : Prop :=
  Grows ar0 ar ∧ Sorted st.regs.val ∧ st = { st0 with regs := st.regs } ∧
    ∀ r x, RegHolds st r x → ar.overflow = false → EntryReg ar ps al r x

theorem LoopInv.step {ps al ar0 st0 ar st ar' st'} (h : LoopInv ps al ar0 st0 ar st)
    (g : Grows ar ar') (srt : Sorted st'.regs.val) (frm : st' = { st with regs := st'.regs })
    (hr : ∀ r x, RegHolds st' r x → RegHolds st r x ∨
      (ar'.overflow = false → EntryReg ar' ps al r x)) :
    LoopInv ps al ar0 st0 ar' st' := by
  obtain ⟨g0, -, frm0, inv⟩ := h
  refine ⟨g0.trans g, srt, ?_, fun r x hx ov => ?_⟩
  · rw [frm]; conv_lhs => rw [frm0]
  · rcases hr r x hx with hx | e
    · have ov0 : ar.overflow = false := by
        cases e1 : ar.overflow
        · rfl
        · rw [g.2 e1] at ov; cases ov
      exact (inv r x hx ov0).mono g.1
    · exact e ov

/-- **The start-contract loop at the entry**: from a state with no registers, the arena grows,
only the register table changes, and every binding is an `EntryReg` (without overflow). -/
theorem path_loop1_entry {ps : List U32} {al : List certfmt.MachLoc} {fi i i1 i2 cc v v1 v2 v3}
    {k : certfmt.ContractExt} {ar0 work st0 code i3 res}
    (hk : ∀ x ∈ k.mach_locs.val, EntryLocR ps al x) (h0 : st0.regs.val = [])
    (h : certcheck_mach.path_check.path_loop1 ar0 fi i i1 i2 cc v v1 v2 v3 work k st0 code i3 =
      ok res) :
    LoopInv ps al ar0 st0 res.1 res.2.2.2.2.2.2.2.2.2.1 := by
  unfold certcheck_mach.path_check.path_loop1 at h
  refine loop_success _ (fun x => LoopInv ps al ar0 st0 x.1 x.2.2.1)
    (fun y => LoopInv ps al ar0 st0 y.1 y.2.2.2.2.2.2.2.2.2.1) ?_ ?_ _ _ ?_ h
  · rintro ⟨ar1, w1, st1, c1, j⟩ x' inv step
    unfold certcheck_mach.path_check.path_loop1.body at step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨p, hp, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨code2, ar2, st2, w2⟩, hsl, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        ok_inj step; subst step
        obtain ⟨hl, hp'⟩ := vidx_ok _ _ _ hp
        have hpm : p ∈ k.mach_locs.val := by rw [hp']; exact List.getElem_mem hl
        obtain ⟨g, srt, frm, hr⟩ := start_loc_entry (hk p hpm) inv.2.1 hsl
        exact inv.step g srt frm hr
      · ok_inj step
    · ok_inj step
  · rintro ⟨ar1, w1, st1, c1, j⟩ y inv step
    unfold certcheck_mach.path_check.path_loop1.body at step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨p, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        ok_inj step
      · ok_inj step; subst step; exact inv
    · ok_inj step; subst step; exact inv
  · refine ⟨Grows.refl _, by simp [h0, Sorted], rfl, fun r x hx => ?_⟩
    obtain ⟨e, he, -⟩ := hx
    simp [h0] at he

end BeamcProofs.CertCheck.BootEntry

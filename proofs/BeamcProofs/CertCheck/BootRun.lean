import BeamcProofs.CertCheck.BootEntry
import BeamcProofs.CertCheck.Rebuild
import BeamcProofs.CertCheck.SubstState

/-!
# Boot: the entry cut's preamble run (rule 12, `start_sound`, P3)

What a `StartRun` of the entry cut builds (`startRun_entry`): the arena grew from the caller's,
no literals (#1694: the entry invariant has no facts), no flags node, no memory writes, epoch 0,
no regions, the epoch's start registers the registers; every register binds a parameter's `Val`
node at its argument register, a `Csr` node of the register itself, or the heap-top register's
`Fresh` node; every start term is a `Val` node.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BootRun

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds)
open BeamcProofs.CertCheck.RegFile (Sorted reg_get_spec)
open BeamcProofs.RouteB.Cut.Wexpand (Grows)
open BeamcProofs.CertCheck.BootEntry

theorem list_clone_id {α} {c : α → Result α} (hc : ∀ a, c a = ok a) (xs : List α) :
    List.clone c xs = ok ⟨xs, rfl⟩ := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    unfold List.clone at ih ⊢
    simp only [List.mapM_with_length, bind_tc_eq]
    rw [ih, bind_ok, hc a, bind_ok]; rfl

theorem vec_clone_id {α} {inst : core.clone.Clone α} (hc : ∀ a, inst.clone a = ok a)
    (v : alloc.vec.Vec α) : alloc.vec.CloneVec.clone inst v = ok v := by
  unfold alloc.vec.CloneVec.clone Slice.clone
  simp only [bind_tc_eq]
  rw [list_clone_id hc, bind_ok, bind_ok]
  congr 1
  cases v
  simp [Slice.val_from]

/-- No facts: `start_facts` changes nothing. -/
theorem start_facts_nil {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {facts : Slice (U32 × BeamcCore.Opt.witness.ValFact)} {lits lits' : certcheck_word.Lits}
    (hf : facts.val = [])
    (h : certcheck_mach.path_check.start_facts ar facts lits = ok (ar', lits')) :
    ar' = ar ∧ lits' = lits := by
  unfold certcheck_mach.path_check.start_facts certcheck_mach.path_check.start_facts_loop at h
  refine loop_success _ (fun x => x.1 = ar ∧ x.2.1 = lits) (fun y => y.1 = ar ∧ y.2 = lits)
    ?_ ?_ _ _ ⟨rfl, rfl⟩ h
  · rintro ⟨a, l, j⟩ x' - step
    unfold certcheck_mach.path_check.start_facts_loop.body at step
    try dsimp only at step
    split at step
    · rename_i hlt
      simp [Slice.len, hf] at hlt
    · ok_inj step
  · rintro ⟨a, l, j⟩ y inv step
    unfold certcheck_mach.path_check.start_facts_loop.body at step
    try dsimp only at step
    split at step
    · rename_i hlt
      simp [Slice.len, hf] at hlt
    · ok_inj step; subst step; exact inv

private theorem vec_index_ok' {α} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  have e : v[i.val]? = v.val[i.val]? := rfl
  rw [e] at h
  rcases hx : v.val[i.val]? with _ | y
  · rw [hx] at h; simp at h
  · rw [hx] at h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    exact ⟨hi, (Result.ok_injective h).symm⟩

/-- **The term loop pushes only for `Term` values**: with no `Term`-typed value, no start term. -/
theorem path_loop0_terms {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {v : alloc.vec.Vec U32} {u : Usize} {res}
    (hv : v.val = [])
    (h : certcheck_mach.path_check.path_loop0 ar f v u = ok res) :
    ∀ t ∈ res.2.2.2.2.2.2.2.2.2.2.val, ∃ n : Nat, f.val_types.val[n]? = some BeamcCore.Opt.ssa.ValType.Term := by
  unfold certcheck_mach.path_check.path_loop0 at h
  refine loop_success _ (fun x => ∀ t ∈ x.2.1.val, ∃ n : Nat, f.val_types.val[n]? = some BeamcCore.Opt.ssa.ValType.Term)
    (fun y => ∀ t ∈ y.2.2.2.2.2.2.2.2.2.2.val, ∃ n : Nat, f.val_types.val[n]? = some BeamcCore.Opt.ssa.ValType.Term)
    ?_ ?_ _ _ (fun t ht => by simp [hv] at ht) h
  · rintro ⟨a, w, j⟩ x' inv step
    unfold certcheck_mach.path_check.path_loop0.body at step
    try dsimp only at step
    split at step
    · obtain ⟨vt, hvt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, hbe, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨a1, w1⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step; subst step
      split at hb
      · rename_i hbt
        obtain ⟨i1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨i2, a2⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨w2, hpush, hb⟩ := (bind_eq_ok _ _ _).mp hb
        change ok _ = ok _ at hb
        ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
        intro t ht
        rw [push_ok _ _ _ hpush] at ht
        rcases List.mem_append.mp ht with ht | -
        · exact inv t ht
        · obtain ⟨hi, rfl⟩ := vec_index_ok' hvt
          refine ⟨j.val, ?_⟩
          rw [List.getElem?_eq_getElem hi]
          congr 1
          unfold ssa.ValType.Insts.CoreCmpPartialEqValType.eq at hbe
          have hbe' := Result.ok_injective hbe
          subst hbt
          revert hbe'
          cases f.val_types.val[j.val] <;> simp [read_discriminant, BeamcCore.Opt.ssa.ValType.read_discriminant] <;> decide
      · ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
        exact inv
    · ok_inj step
  · rintro ⟨a, w, j⟩ y inv step
    unfold certcheck_mach.path_check.path_loop0.body at step
    try dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
    · ok_inj step; subst step; exact inv

/-- **The term loop** (`path_loop0`): the arena grows; every term it pushes is a `Val` node
(without overflow). -/
theorem path_loop0_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {v : alloc.vec.Vec U32} {u : Usize} {res}
    (hv : v.val = [])
    (h : certcheck_mach.path_check.path_loop0 ar f v u = ok res) :
    Grows ar res.1 ∧ (res.1.overflow = false →
      ∀ t ∈ res.2.2.2.2.2.2.2.2.2.2.val, ∃ k, res.1.nodes.val[t.val]? = some (.Val k)) := by
  unfold certcheck_mach.path_check.path_loop0 at h
  refine loop_success _ (fun x => Grows ar x.1 ∧ (x.1.overflow = false →
      ∀ t ∈ x.2.1.val, ∃ k, x.1.nodes.val[t.val]? = some (.Val k)))
    (fun y => Grows ar y.1 ∧ (y.1.overflow = false →
      ∀ t ∈ y.2.2.2.2.2.2.2.2.2.2.val, ∃ k, y.1.nodes.val[t.val]? = some (.Val k)))
    ?_ ?_ _ _ ⟨Grows.refl _, fun _ t ht => by simp [hv] at ht⟩ h
  · rintro ⟨a, w, j⟩ x' ⟨g, inv⟩ step
    unfold certcheck_mach.path_check.path_loop0.body at step
    try dsimp only at step
    split at step
    · obtain ⟨vt, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨a1, w1⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step; subst step
      split at hb
      · obtain ⟨i1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨i2, a2⟩, hval, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨w2, hpush, hb⟩ := (bind_eq_ok _ _ _).mp hb
        change ok _ = ok _ at hb
        ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
        unfold ssa_sym.sym.Arena.val at hval
        obtain ⟨p1, n1, s1⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hval
        refine ⟨g.trans ⟨p1, s1⟩, fun ov t ht => ?_⟩
        rw [push_ok _ _ _ hpush] at ht
        rcases List.mem_append.mp ht with ht | ht
        · have ov0 : a.overflow = false := by
            cases e1 : a.overflow
            · rfl
            · rw [s1 e1] at ov; cases ov
          obtain ⟨k, hk⟩ := inv ov0 t ht
          exact ⟨k, BeamcProofs.RouteB.Cut.Wexpand.prefix_get p1 hk⟩
        · simp at ht; subst ht
          rcases n1 with o | n1
          · rw [o] at ov; cases ov
          exact ⟨_, n1⟩
      · ok_inj hb; obtain ⟨rfl, rfl⟩ := hb
        exact ⟨g, inv⟩
    · ok_inj step
  · rintro ⟨a, w, j⟩ y inv step
    unfold certcheck_mach.path_check.path_loop0.body at step
    try dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
    · ok_inj step; subst step; exact inv

/-- **What the entry preamble builds.** -/
structure EntryStart (ps : List U32) (al : List certfmt.MachLoc) (hr : U32)
    (ar0 ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st : certcheck_mach.MState)
    (lits : certcheck_word.Lits) : Prop where
  grows : Grows ar0 ar
  lits : lits.v.val = []
  flags : st.flags = ssa_sym.sym.NONE
  mem : st.mem.val = []
  epoch : st.epoch = 0#u32
  tags : st.tags.val = []
  sizes : st.sizes.val = []
  room : st.room = 0#i64
  heap0 : st.heap0 = ssa_sym.sym.NONE
  eregs : st.epoch_regs = st.regs
  sorted : Sorted st.regs.val
  regs : ar.overflow = false → ∀ r x, RegHolds st r x →
    EntryReg ar ps al r x ∨ (r = hr.val ∧ ∃ k, ar.nodes.val[x]? = some (.Fresh k))
  terms : ar.overflow = false → ∀ t ∈ st.terms.val, ∃ k, ar.nodes.val[t.val]? = some (.Val k)

/-- **The entry preamble** (`StartRun` at the entry cut): its locations are `EntryLocR`
(`entry_ok_spec` with `ArgsInRegs`, `EntryWordAtReg`), its invariant has no facts (#1694). -/
theorem startRun_entry' {f : BeamcCore.Opt.ssa.SsaFunction} {cert : certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {c : Nat} {ar0 ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {work work1 : U64} {st : certcheck_mach.MState} {env : alloc.vec.Vec U32}
    {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits} {ps : List U32}
    (hk : ∀ (hc : c < cert.contracts.val.length),
      ∀ x ∈ (cert.contracts.val[c]).mach_locs.val, EntryLocR ps abi.arg_locs.val x)
    (hfacts : ∀ (hi : c < cert.cut.inv.val.length), (cert.cut.inv.val[c]).facts.val = [])
    (h : BeamcProofs.CertCheck.CutWalk.StartRun f cert abi c ar0 work work1 ar st env rd lits) :
    EntryStart ps abi.arg_locs.val abi.heap_reg ar0 ar st lits ∧
      (∀ t ∈ st.terms.val, ∃ n : Nat, f.val_types.val[n]? = some BeamcCore.Opt.ssa.ValType.Term) ∧
      st.stack_lo = abi.stack_lo ∧ st.stack_hi = abi.stack_hi := by
  obtain ⟨hkc, hic, st0, ar1, ar2, ar3, v4, st1, st2, v11, v14, hnew, hl0, hl1, hhr, hcl, rfl, -,
    -, -, hsf⟩ := h
  unfold certcheck_mach.MState.new at hnew
  have e0 := Result.ok_injective hnew
  subst e0
  obtain ⟨g1, t1⟩ := path_loop0_spec rfl hl0
  have tt := path_loop0_terms rfl hl0
  have L := path_loop1_entry (hk hkc) rfl hl1
  obtain ⟨g2, srt2, frm2, reg2⟩ := L
  try dsimp only at g1
  try dsimp only at t1
  try dsimp only at g2
  try dsimp only at srt2
  try dsimp only at frm2
  try dsimp only at reg2
  obtain ⟨rfl, rfl⟩ := start_facts_nil (by simpa using hfacts hic) hsf
  rw [vec_clone_id (fun _ => rfl)] at hcl
  have hv11 := (Result.ok_injective hcl).symm
  subst hv11
  -- the heap-top register
  have heap : Grows ar2 ar ∧ Sorted st2.regs.val ∧ st2 = { st1 with regs := st2.regs } ∧
      (ar.overflow = false → ∀ r x, RegHolds st2 r x →
        RegHolds st1 r x ∨ (r = abi.heap_reg.val ∧ ∃ k, ar.nodes.val[x]? = some (.Fresh k))) := by
    split at hhr
    · obtain ⟨⟨x, a, s⟩, hg, hhr⟩ := (bind_eq_ok _ _ _).mp hhr
      change ok _ = ok _ at hhr
      ok_inj hhr; obtain ⟨rfl, rfl⟩ := hhr
      obtain ⟨srt, hc⟩ := reg_get_spec srt2 hg
      rcases hc with ⟨rfl, rfl, -⟩ | ⟨hf, -, frm, holds⟩
      · exact ⟨Grows.refl _, srt, rfl, fun _ _ _ hx => Or.inl hx⟩
      · obtain ⟨pre, ovf, -⟩ := BeamcProofs.CertCheck.Rebuild.fresh_grow hf
        refine ⟨⟨pre, ovf⟩, srt, frm, fun ov r y hy => ?_⟩
        rcases (holds r y).mp hy with ⟨rfl, rfl⟩ | hy
        · obtain ⟨hid, hn⟩ := BeamcProofs.CertCheck.SubstState.fresh_node hf ov
          refine Or.inr ⟨rfl, ?_⟩
          rw [hn, hid, List.getElem?_append_right (Nat.le_refl _)]
          simp
        · exact Or.inl hy
    · ok_inj hhr; obtain ⟨rfl, rfl⟩ := hhr
      exact ⟨Grows.refl _, srt2, rfl, fun _ _ _ hx => Or.inl hx⟩
  obtain ⟨g3, srt3, frm3, reg3⟩ := heap
  have sticky : ∀ {a b : BeamcCore.Opt.ssa_sym.sym.Arena}, Grows a b → b.overflow = false →
      a.overflow = false := fun {a b} g ov => by
    cases e1 : a.overflow
    · rfl
    · rw [g.2 e1] at ov; cases ov
  refine ⟨⟨g1.trans (g2.trans g3), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    rfl, srt3, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals try (rw [frm3, frm2] <;> rfl)
  · intro ov r x hx
    rcases reg3 ov r x hx with hx | e
    · exact Or.inl ((reg2 r x hx (sticky g3 ov)).mono g3.1)
    · exact Or.inr e
  · intro ov t ht
    have ht' : t ∈ v4.val := by rw [frm3, frm2] at ht; exact ht
    obtain ⟨k, hk⟩ := t1 (sticky (g2.trans g3) ov) t ht'
    exact ⟨k, BeamcProofs.RouteB.Cut.Wexpand.prefix_get (g2.trans g3).1 hk⟩
  · intro t ht
    have ht' : t ∈ v4.val := by rw [frm3, frm2] at ht; exact ht
    exact tt t ht'


theorem startRun_entry {f : BeamcCore.Opt.ssa.SsaFunction} {cert : certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {c : Nat} {ar0 ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {work work1 : U64} {st : certcheck_mach.MState} {env : alloc.vec.Vec U32}
    {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits} {ps : List U32}
    (hk : ∀ (hc : c < cert.contracts.val.length),
      ∀ x ∈ (cert.contracts.val[c]).mach_locs.val, EntryLocR ps abi.arg_locs.val x)
    (hfacts : ∀ (hi : c < cert.cut.inv.val.length), (cert.cut.inv.val[c]).facts.val = [])
    (h : BeamcProofs.CertCheck.CutWalk.StartRun f cert abi c ar0 work work1 ar st env rd lits) :
    EntryStart ps abi.arg_locs.val abi.heap_reg ar0 ar st lits :=
  (startRun_entry' hk hfacts h).1

/-- **A real `ctx` offset is nonnegative** (the named offsets and the X-register window are). -/
theorem ctx_real_offset_nonneg {k : I64} (h : certcheck_mach.ctx_real_offset k = ok true) :
    0 ≤ k.val := by
  unfold certcheck_mach.ctx_real_offset at h
  obtain ⟨found, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  have hf : found = true → 0 ≤ k.val := by
    unfold certcheck_mach.ctx_real_offset_loop at hl
    refine loop_success _ (fun x => x.1 = true → 0 ≤ k.val) (fun y => y = true → 0 ≤ k.val)
      ?_ ?_ _ _ (fun e => by cases e) hl
    · rintro ⟨fd, i⟩ x' inv step
      unfold certcheck_mach.ctx_real_offset_loop.body at step
      obtain ⟨sl, -, step⟩ := (bind_eq_ok _ _ _).mp step
      dsimp only at step
      split at step
      · split at step
        · ok_inj step
        · obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨i4, -, step⟩ := (bind_eq_ok _ _ _).mp step
          ok_inj step; subst step
          intro he
          have e3 : i3 = k := of_decide_eq_true he
          subst e3
          change ok _ = ok _ at hi3
          have c3 := Result.ok_injective hi3
          subst c3
          unfold Array.index_usize at hi2
          split at hi2
          · simp at hi2
          · rename_i y hy
            have e2 := Result.ok_injective hi2
            subst e2
            rw [Array.getElem?_Usize_eq] at hy
            have hm := List.mem_of_getElem? hy
            have key : ∀ z ∈ (Array.make 9#usize [abi.CTX_OFF_SAVED_PC, abi.CTX_OFF_SAVED_SP,
                abi.CTX_OFF_HEAP_TOP, abi.CTX_OFF_HEAP_LIMIT, abi.CTX_OFF_STACK_LIMIT,
                abi.CTX_OFF_REDS_LEFT, abi.CTX_OFF_EXC_CLASS, abi.CTX_OFF_EXC_REASON,
                abi.CTX_OFF_EXC_TRACE] (by rfl)).val, 0 ≤ (IScalar.cast IScalarTy.I64 z).val := by
              decide +kernel
            exact key _ hm
      · ok_inj step
    · rintro ⟨fd, i⟩ y inv step
      unfold certcheck_mach.ctx_real_offset_loop.body at step
      obtain ⟨sl, -, step⟩ := (bind_eq_ok _ _ _).mp step
      dsimp only at step
      split at step
      · split at step
        · ok_inj step; rename_i hfd; subst step; exact fun _ => inv hfd
        · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
          ok_inj step
      · ok_inj step; subst step; exact inv
  obtain ⟨x0, hx0, h⟩ := (bind_eq_ok _ _ _).mp h
  change ok _ = ok _ at hx0
  have c0 := Result.ok_injective hx0
  subst c0
  split at h
  · rename_i hfd; exact hf hfd
  · split at h
    · rename_i hge
      have : (IScalar.cast .I64 abi.CTX_OFF_X_REGS).val = 104 := by decide +kernel
      have hv : (IScalar.cast .I64 abi.CTX_OFF_X_REGS).val ≤ k.val := hge
      omega
    · ok_inj h

end BeamcProofs.CertCheck.BootRun

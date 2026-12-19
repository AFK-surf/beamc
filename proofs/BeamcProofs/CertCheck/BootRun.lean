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

/-- `csr_home_nodes` (the CSR save-slot address nodes, #1871) only grows the arena. -/
theorem csr_home_nodes_grows {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {slots : Slice (U32 × I64)} {out : alloc.vec.Vec (U32 × U32)}
    (h : certcheck_mach.csr_home_nodes ar slots = ok (out, ar')) : Grows ar ar' := by
  unfold certcheck_mach.csr_home_nodes certcheck_mach.csr_home_nodes_loop at h
  refine loop_success _ (fun x => Grows ar x.1) (fun y => Grows ar y.2) ?_ ?_ _ _
    (Grows.refl _) h
  · rintro ⟨a, o, j⟩ x' inv step
    unfold certcheck_mach.csr_home_nodes_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨base, a1⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨i2, i3⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨a2, ad⟩, ha, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step; subst step
      have g1 := BeamcProofs.RouteB.Cut.Wexpand.intern_grows hb
      refine inv.trans (g1.trans ?_)
      split at ha
      · ok_inj ha; obtain ⟨rfl, rfl⟩ := ha; exact Grows.refl _
      · obtain ⟨_, -, ha⟩ := (bind_eq_ok _ _ _).mp ha
        obtain ⟨⟨k, a3⟩, hk, ha⟩ := (bind_eq_ok _ _ _).mp ha
        obtain ⟨⟨a4, a5⟩, hadd, ha⟩ := (bind_eq_ok _ _ _).mp ha
        have e := Result.ok_injective ha
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact (BeamcProofs.RouteB.Cut.Wexpand.imm_grows' hk).trans
          (BeamcProofs.RouteB.Cut.Wexpand.add_grows hadd)
    · ok_inj step
  · rintro ⟨a, o, j⟩ y inv step
    unfold certcheck_mach.csr_home_nodes_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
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
  memFacts : st.mem_facts.val ≤ st.mem.val.length
  /-- NO-PIN-BIND: the entry binds neither SP nor `ctx` (`start_loc` and `reg_get` refuse them). -/
  nopin : BeamcProofs.RouteB.Checker.MachInv.NoPinBind st

/-- **The entry preamble** (`StartRun` at the entry cut): its locations are `EntryLocR`
(`entry_ok_spec` with `ArgsInRegs`), its invariant has no facts (#1694). Every start term is a
`Term`-lane parameter's `Val` node (`start_term`, R3 `37a234b7`). -/
theorem startRun_entry' {f : BeamcCore.Opt.ssa.SsaFunction} {cert : certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {bifs : Slice (U32 × U32 × Usize)}
    {c : Nat} {ar0 ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {work work1 : U64} {st : certcheck_mach.MState} {env : alloc.vec.Vec U32}
    {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits}
    {ps : List U32}
    (hk : ∀ (hc : c < cert.contracts.val.length),
      ∀ x ∈ (cert.contracts.val[c]).mach_locs.val, EntryLocR ps abi.arg_locs.val x)
    (hfacts : ∀ (hi : c < cert.cut.inv.val.length), (cert.cut.inv.val[c]).facts.val = [])
    (h : BeamcProofs.CertCheck.CutWalk.StartRun f cert abi bifs c ar0 work work1 ar st env rd lits) :
    EntryStart ps abi.arg_locs.val abi.heap_reg ar0 ar st lits ∧ TermsP f ps ar st ∧
      st.stack_lo = abi.stack_lo ∧ st.stack_hi = abi.stack_hi := by
  obtain ⟨hkc, hic, st0, st1, st2, arH, ar1, ar2, vub, homes, v11, v14, l0, bf, hnew, -, hhome,
    hl0, hhr, hcl, rfl, hlits, -, -, -, -, hsf⟩ := h
  have g0 := csr_home_nodes_grows hhome
  unfold certcheck_mach.MState.new at hnew
  have e0 := Result.ok_injective hnew
  subst e0
  have L := path_loop0_entry (f := f) (hk hkc) rfl rfl hl0
  obtain ⟨g2, srt2, frm2, reg2, terms2, np1⟩ := L
  try dsimp only at g2
  try dsimp only at srt2
  try dsimp only at frm2
  try dsimp only at reg2
  try dsimp only at terms2
  obtain ⟨har, hlt⟩ := start_facts_nil (by simpa using hfacts hic) hsf
  subst ar
  subst hlt
  unfold certcheck_word.Lits.new at hlits
  ok_inj hlits
  subst hlits
  rw [vec_clone_id (fun _ => rfl)] at hcl
  have hv11 := (Result.ok_injective hcl).symm
  subst hv11
  -- the heap-top register
  have heap : Grows ar1 ar2 ∧ Sorted st2.regs.val ∧
      st2 = { st1 with mem_facts := alloc.vec.Vec.len st1.mem, regs := st2.regs } ∧
      (ar2.overflow = false → ∀ r x, RegHolds st2 r x →
        RegHolds st1 r x ∨ (r = abi.heap_reg.val ∧ ∃ k, ar2.nodes.val[x]? = some (.Fresh k))) := by
    split at hhr
    · obtain ⟨⟨x, a, s⟩, hg, hhr⟩ := (bind_eq_ok _ _ _).mp hhr
      change ok _ = ok _ at hhr
      ok_inj hhr; obtain ⟨rfl, rfl⟩ := hhr
      obtain ⟨srt, hc⟩ := reg_get_spec (st := { st1 with mem_facts := alloc.vec.Vec.len st1.mem }) srt2 hg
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
  have np2 : BeamcProofs.RouteB.Checker.MachInv.NoPinBind st2 := by
    split at hhr
    · obtain ⟨⟨x, a, s⟩, hg, hhr⟩ := (bind_eq_ok _ _ _).mp hhr
      change ok _ = ok _ at hhr
      ok_inj hhr; obtain ⟨rfl, rfl⟩ := hhr
      exact BeamcProofs.CertCheck.SubstState.noPinBind_regGet hg np1
    · ok_inj hhr; obtain ⟨rfl, rfl⟩ := hhr
      exact np1
  obtain ⟨g3, srt3, frm3, reg3⟩ := heap
  have sticky : ∀ {a b : BeamcCore.Opt.ssa_sym.sym.Arena}, Grows a b → b.overflow = false →
      a.overflow = false := fun {a b} g ov => by
    cases e1 : a.overflow
    · rfl
    · rw [g.2 e1] at ov; cases ov
  have g4 : Grows ar2 ar2 := Grows.refl _
  refine ⟨⟨g0.trans (g2.trans (g3.trans g4)), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    rfl, srt3, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals try exact np2
  all_goals try (rw [frm3, frm2] <;> rfl)
  all_goals try (rw [frm3]; exact Nat.le_refl _)
  · intro ov r x hx
    rcases reg3 (sticky g4 ov) r x hx with hx | e
    · exact Or.inl (((reg2 r x hx (sticky (g3.trans g4) ov)).mono g3.1).mono g4.1)
    · obtain ⟨e1, k, hk⟩ := e
      exact Or.inr ⟨e1, k, BeamcProofs.RouteB.Cut.Wexpand.prefix_get g4.1 hk⟩
  · intro ov t ht
    have ht' : t ∈ st1.terms.val := by rw [frm3] at ht; exact ht
    obtain ⟨u, -, -, hn⟩ := terms2 t ht'
    exact ⟨u, BeamcProofs.RouteB.Cut.Wexpand.prefix_get (g3.trans g4).1 (hn (sticky (g3.trans g4) ov))⟩
  · intro t ht
    have ht' : t ∈ st1.terms.val := by rw [frm3] at ht; exact ht
    obtain ⟨u, hj, hty, hn⟩ := terms2 t ht'
    exact ⟨u, hj, hty, fun ov => BeamcProofs.RouteB.Cut.Wexpand.prefix_get (g3.trans g4).1
      (hn (sticky (g3.trans g4) ov))⟩


theorem startRun_entry {f : BeamcCore.Opt.ssa.SsaFunction} {cert : certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {bifs : Slice (U32 × U32 × Usize)}
    {c : Nat} {ar0 ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {work work1 : U64} {st : certcheck_mach.MState} {env : alloc.vec.Vec U32}
    {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits}
    {ps : List U32}
    (hk : ∀ (hc : c < cert.contracts.val.length),
      ∀ x ∈ (cert.contracts.val[c]).mach_locs.val, EntryLocR ps abi.arg_locs.val x)
    (hfacts : ∀ (hi : c < cert.cut.inv.val.length), (cert.cut.inv.val[c]).facts.val = [])
    (h : BeamcProofs.CertCheck.CutWalk.StartRun f cert abi bifs c ar0 work work1 ar st env rd lits) :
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

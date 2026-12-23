import BeamcProofs.CertCheck.PathWords

/-!
# An exit's callee-saved registers hold their entry words (CUT-P-ENDS; LV)

At a `Return` or a `TailCall` the checker reads each callee-saved register and asks that its node is the register's
entry leaf (`csr_exit_ok`). `csr_held` reads that off the loop: the state already held the leaf (a register the state
does not name reads a new `Fresh` node, which is no leaf). `exit_csrs`: in the end checks' valuation the machine's
registers are the activation's entry words. The consumer is the callee's contract at its return
(`RetMach.ret_into`'s `csrBack`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CsrWords

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.AddSound (prefix_getElem?)
open BeamcProofs.CertCheck.AliveCollect (regGet_only)
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.SsaSym.W

/-- `reg_get`'s state names only what it named before and `Fresh` nodes, so a leaf it names it named before. -/
theorem held_before {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st1 : certcheck_mach.MState} {r x : U32}
    (h : certcheck_mach.reg_get ar st r = ok (x, ar1, st1)) (no : ar1.overflow = false) {q v : Nat} {c : U8}
    (hv : RegHolds st1 q v) (hc : ar1.nodes.val[v]? = some (.Csr c) ∨ ∀ k, ar1.nodes.val[v]? ≠ some (.Fresh k)) :
    RegHolds st q v := by
  obtain ⟨e, he, h1, h2⟩ := hv
  rcases (regGet_only h).2.2.2 no e he with m | ⟨k, hk⟩
  · exact ⟨e, m, h1, h2⟩
  · rw [h2] at hk
    rcases hc with hc | hc
    · rw [hc] at hk; cases hk
    · exact absurd hk (hc k)

/-- What the loop knows after `i` registers: the state names what it named at the start and `Fresh` nodes; and while
every register passed, each of the first `i` held its entry leaf from the start. -/
def Passed (st0 : certcheck_mach.MState)
    (x : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState × Bool × Usize) : Prop :=
  x.1.overflow = false →
    (∀ e ∈ x.2.1.regs.val, e ∈ st0.regs.val ∨ ∃ k, x.1.nodes.val[e.2.val]? = some (.Fresh k)) ∧
    (x.2.2.1 = true → ∀ j < x.2.2.2.val, ∀ r, ([3, 5, 12] : List Nat)[j]? = some r →
      ∃ v c, RegHolds st0 r v ∧ c.val = r ∧ x.1.nodes.val[v]? = some (.Csr c))

theorem passed_step {st0 : certcheck_mach.MState}
    {x x' : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState × Bool × Usize} (h : Passed st0 x)
    (run : certcheck_mach.path_check.csr_exit_ok_loop.body mach.X86_CSR true x.1 x.2.1 x.2.2.1 x.2.2.2 =
      ok (cont x')) : Passed st0 x' := by
  obtain ⟨ar, st, o, i⟩ := x
  obtain ⟨ar', st', o', i'⟩ := x'
  unfold certcheck_mach.path_check.csr_exit_ok_loop.body at run
  simp only [if_true, lift, bind_ok] at run
  split at run
  swap
  · exact absurd (Result.ok_injective run) (by simp)
  split at run
  swap
  · exact absurd (Result.ok_injective run) (by simp)
  rename_i hi ho
  obtain ⟨i2, hi2, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨v, ar1, st1⟩, hg, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨u, ar2⟩, hn, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i4, hi4, run⟩ := (bind_eq_ok _ _ _).mp run
  have e := Result.ok_injective run
  simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  intro no
  dsimp only at no ⊢
  have hi4' : i4.val = i.val + 1 := by
    have := UScalar.add_equiv i 1#usize; rw [hi4] at this; simp at this; omega
  obtain ⟨hnode, p12, no1⟩ := BeamcProofs.CertCheck.AddSound.intern_node hn (List.prefix_refl _) no
  obtain ⟨⟨p01, ov, -⟩, -, -, new⟩ := regGet_only hg
  have no0 : ar.overflow = false := by
    cases e : ar.overflow
    · rfl
    · rw [ov e] at no1; cases no1
  obtain ⟨old, done⟩ := h no0
  have old1 : ∀ e ∈ st1.regs.val, e ∈ st0.regs.val ∨ ∃ k, ar1.nodes.val[e.2.val]? = some (.Fresh k) := by
    intro e he
    rcases new no1 e he with m | m
    · rcases old e m with m | ⟨k, hk⟩
      · exact .inl m
      · exact .inr ⟨k, prefix_getElem? p01 hk⟩
    · exact .inr m
  refine ⟨fun e he => (old1 e he).imp id fun ⟨k, hk⟩ => ⟨k, prefix_getElem? p12 hk⟩, fun hv j hj r hr => ?_⟩
  by_cases hji : j < i.val
  · obtain ⟨w, c, h1, h2, h3⟩ := done ho j hji r hr
    exact ⟨w, c, h1, h2, prefix_getElem? p12 (prefix_getElem? p01 h3)⟩
  obtain rfl : j = i.val := by omega
  obtain ⟨hil, rfl⟩ := BeamcProofs.CertCheck.SegprodGcInline.aidx_ok _ _ _ hi2
  have hr2 := BeamcProofs.CertCheck.SegprodGcInline.csr_idx i.val hil
  rw [hr] at hr2
  have hr3 := Option.some.inj hr2
  obtain rfl : v = u := by simpa using hv
  obtain ⟨e, he, h1, h2⟩ := (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).2
  refine ⟨v.val, _, ?_, ?_, hnode⟩
  · rcases old1 e he with m | ⟨k, hk⟩
    · exact ⟨e, m, h1.trans hr3.symm, h2⟩
    · rw [h2] at hk
      have hk' := prefix_getElem? p12 hk
      rw [hnode] at hk'
      cases hk'
  · rw [hr3]
    simp

/-- **`csr_exit_ok` accepted**: the state already held each callee-saved register's entry leaf. -/
theorem csr_held {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {ts : ssa_sym.ssa.TermSym} (h : certcheck_mach.path_check.csr_exit_ok ar st ts = ok (opt_verify.VALID, ar', st'))
    (hts : (∃ xs, ts = .Return xs) ∨ ∃ g xs, ts = .TailCall g xs) (no : ar'.overflow = false) {r : Nat}
    (hr : r ∈ ([3, 5, 12] : List Nat)) :
    ∃ v c, RegHolds st r v ∧ c.val = r ∧ ar'.nodes.val[v]? = some (.Csr c) := by
  unfold certcheck_mach.path_check.csr_exit_ok at h
  have key : (do
      let (ar1, st1, ok1) ←
        certcheck_mach.path_check.csr_exit_ok_loop ar st mach.X86_CSR true true 0#usize
      if ok1 then ok (opt_verify.VALID, ar1, st1) else ok (certcheck.CC_END, ar1, st1)) =
      ok (opt_verify.VALID, ar', st') := by
    rcases hts with ⟨xs, rfl⟩ | ⟨g, xs, rfl⟩ <;> simpa using h
  obtain ⟨⟨ar1, st1, o⟩, hl, key⟩ := (bind_eq_ok _ _ _).mp key
  change (if o = true then _ else _) = _ at key
  split at key
  swap
  · have e := Result.ok_injective key
    simp [opt_verify.VALID, certcheck.CC_END] at e
  rename_i ho
  have e := Result.ok_injective key
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  unfold certcheck_mach.path_check.csr_exit_ok_loop at hl
  have q := BeamcProofs.Opt.Escape.loop_success _ (Passed st)
    (fun y => y.1.overflow = false → y.2.2 = true → ∀ r ∈ ([3, 5, 12] : List Nat),
      ∃ v c, RegHolds st r v ∧ c.val = r ∧ y.1.nodes.val[v]? = some (.Csr c))
    (fun x x' hx run => passed_step hx run) (fun x y hx run => ?_) _ _
    (fun _ => ⟨fun e he => .inl he, fun _ j hj => absurd hj (Nat.not_lt_zero _)⟩) hl
  · exact q no ho r hr
  · obtain ⟨a, s, o, i⟩ := x
    unfold certcheck_mach.path_check.csr_exit_ok_loop.body at run
    simp only [if_true, lift, bind_ok] at run
    split at run
    · split at run
      · obtain ⟨_, -, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨_, _, _⟩, -, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨_, _⟩, -, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, -, run⟩ := (bind_eq_ok _ _ _).mp run
        exact absurd (Result.ok_injective run) (by simp)
      · rename_i ho
        have e := Result.ok_injective run
        simp only [ControlFlow.done.injEq] at e
        subst e
        exact fun _ h => absurd h ho
    · rename_i hi
      have e := Result.ok_injective run
      simp only [ControlFlow.done.injEq] at e
      subst e
      intro no ho r hr
      have hi3 : 3 ≤ i.val := by
        have h3 : ¬ (i.val < (Slice.len (Array.to_slice mach.X86_CSR)).val) := hi
        have : (Slice.len (Array.to_slice mach.X86_CSR)).val = 3 := by simp
        omega
      obtain ⟨j, hj, hjr⟩ := List.getElem_of_mem hr
      have hj3 : j < 3 := by simpa using hj
      exact (hx no).2 ho j (by dsimp only; omega) r (by rw [List.getElem?_eq_getElem hj, hjr])

variable {World : Type}

/-- **At an exit the callee-saved registers hold the activation's entry words.** -/
theorem exit_csrs (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {stp : U32} {e : opt_verify.seg.SegEnd}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false))
    {ts : ssa_sym.ssa.TermSym} (hx : ExitCsr X pi ci ar0 w0 e ts)
    (hts : (∃ xs, ts = .Return xs) ∨ ∃ g xs, ts = .TailCall g xs)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {st4 : certcheck_mach.MState} {psS0 : certcheck_mach.path_check.P}
    (er : EndRead X.abi.heap_reg ar st arS0 st4 psS0) (fa0 : Facts arS0)
    {arF : BeamcCore.Opt.ssa_sym.sym.Arena} (pre : arS0.nodes.val <+: arF.nodes.val) {Es : BeamcProofs.SsaSym.Env}
    {hv : BeamcProofs.Sim.HeapView} {RT : Reads} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {npin : Nat → Option (BitVec 64)} {entryCsr : Nat → BitVec 64} {psE : certcheck_mach.path_check.P} {E : WEnv}
    {ρ : Nat → BitVec 64} (ev : EndVal X Es hv RT ma npin entryCsr st4 arF psE E ρ) {r : Nat}
    (hr : r ∈ ([3, 5, 12] : List Nat)) : RT.reg r = entryCsr r := by
  obtain ⟨arT, stT, ar6, st6, arC, ar7, st7, hte, hst, g6, hcs, hE⟩ := hx
  obtain ⟨-, rfl, rfl⟩ := hte.of_iter ht hpc hsg hi
  have gC : Fr arC ar7 := PathGrows.gt_csr_exit_ok _ hcs
  have bd7 : (absArena ar7).length < BeamcProofs.SsaSym.NONE := by
    simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
    have := hE.2.1; omega
  have p7 : ar6.nodes.val <+: ar7.nodes.val :=
    BeamcProofs.SsaSym.Ext.ext_prefix ((g6.trans gC).2 hE.1.2.2.1 bd7)
  have no6 : ar6.overflow = false := by
    cases h : ar6.overflow
    · rfl
    · have := (g6.trans gC).1 h; rw [hE.1.2.2.1] at this; cases this
  obtain ⟨v, c, h6, hcr, hnode⟩ := csr_held hcs hts hE.1.2.2.1 hr
  -- the state read by the check is the walk's last, but for the heap register's read
  have rd : (ar6 = ar ∧ st6 = st) ∨ ∃ x, certcheck_mach.reg_get ar st X.abi.heap_reg = ok (x, ar6, st6) := by
    obtain ⟨s4, heap, s5, heap0, room, h1, h2, h3⟩ := hst
    have e65 : st6 = s5 := by
      split at h3 <;>
        · have e := Result.ok_injective h3
          simp only [Prod.mk.injEq] at e
          exact e.1.symm
    have e54 : s5 = s4 := by
      split at h2
      · have e := Result.ok_injective h2
        simp only [Prod.mk.injEq] at e
        exact e.1.symm
      · obtain ⟨_, -, h2⟩ := (bind_eq_ok _ _ _).mp h2
        have e := Result.ok_injective h2
        simp only [Prod.mk.injEq] at e
        exact e.1.symm
    subst e65 e54
    split at h1
    · have e := Result.ok_injective h1
      simp only [Prod.mk.injEq] at e
      exact .inl ⟨e.1.symm, e.2.1.symm⟩
    · obtain ⟨⟨x, a, s⟩, hg, h1⟩ := (bind_eq_ok _ _ _).mp h1
      have e := Result.ok_injective h1
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact .inr ⟨x, hg⟩
  have h0 : RegHolds st r v ∧ ar.nodes.val <+: ar6.nodes.val := by
    rcases rd with ⟨rfl, rfl⟩ | ⟨x, hg⟩
    · exact ⟨h6, List.prefix_refl _⟩
    · refine ⟨held_before hg no6 (c := c) h6 (.inr fun k hk => ?_), (regGet_only hg).1.1⟩
      have := prefix_getElem? p7 hk
      rw [hnode] at this
      cases this
  have ss := er.step.1
  have faA : Facts ar := BeamcProofs.CertCheck.Walk.facts_back ss fa0
  have ia := (BeamcProofs.CertCheck.InArenaWalk.heapReg_end R gcG ht hpc hsg hi faA).1
  have hvl : v < ar.nodes.val.length := ia.1.2.1 r v h0.1
  have hn : ar.nodes.val[v]? = some (.Csr c) := by
    have h := List.getElem?_eq_getElem hvl
    rw [h, ← prefix_getElem? (h0.2.trans p7) h, hnode]
  have hF : (wArena arF)[v]? = some (.Csr c) := by
    rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?, prefix_getElem? (ss.1.1.trans pre) hn]
    rfl
  have h1 := ev.pv.csr v c hF
  rw [ev.csr, hcr] at h1
  rw [ev.regs r v (ss.2.1 r v h0.1)]
  exact (Option.some.inj h1).symm

end BeamcProofs.CertCheck.CsrWords

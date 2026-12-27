import BeamcProofs.CertCheck.CsrHomesAt
import BeamcProofs.CertCheck.BarNcKeep
import BeamcProofs.CertCheck.BarResHeld
import BeamcProofs.CertCheck.GcMachBarrier

/-!
# The entry words and saved registers across a collecting barrier (CSR-OWNROOTS-BARRIER; P3)

`GcMachBarrier.BarSite.keptReg` / `.csr` at a collecting `Barrier` step, from the call's row. The
barrier differs from an inline `Gc` step in two ways:

* its **saved locations** are not `with_csrs`: they are `unwritten_regs`, every register the walk
  state binds that the step does not write. `savedOk_barrier`: at a step whose writes name every
  location of `segprod::call_clobbers`, such a register is callee-saved, SP or `ctx`
  (P4's `BarNcKeep.unwritten_kept`, the walk's registers being `reg_roles`). The row keeps SP and
  `ctx`, and a callee-saved register that is no machine root (`CsrSiteMach.savedKeep_of_row`);
* its **root list** is `call_roots`, the safepoint's row (`gc_roots`): it lists every `PhysReg` root
  of the call's StackMap row (`ownRoots_barrier`).

The call itself enters as `CallContract.CallBack`: what a runtime row or a compiled callee gives the
caller at its return (`barSite_regs`).

The program's StackMap row after the call is the safepoint's: `Top/CallStackRoots.stackRoots_call`,
for every call op, at the selected program's roots (`machStackRoots`). From `MfIn` alone only
`stackRoots_callFunc` / `stackRoots_callRt`: it says nothing of the row after a `CallInd`.
-/

namespace BeamcProofs.CertCheck.BarCsrSite

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok loop_ind vidx_ok sidx_ok add1_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.RouteB.Checker.CallContract (CallBack)
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.WalkGcStep (SavedKeep)
open BeamcProofs.CertCheck.GcMachProd (CsrSite)
open BeamcProofs.CertCheck.SegprodGcInline
open BeamcProofs.CertCheck.SegprodGcSite
open BeamcProofs.CertCheck.GcRootsCover (ownRoots_of_row)
open BeamcProofs.CertCheck.CsrSiteMach
open BeamcProofs.CertCheck.SegprodClobbers (CsrX86)
open BeamcProofs.CertCheck.Region (Zones)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.CertBridge (MfIn rootAbs rootsAfterMf)

/-! ## `unwritten_regs` -/

/-- `written_at` misses no write. -/
theorem written_at_false {ws : Slice opt_verify.seg.Write} {r : U32}
    (h : certcheck_mach.written_at ws (.Reg r) = ok false) : ∀ w ∈ ws.val, w.loc ≠ .Reg r := by
  unfold certcheck_mach.written_at certcheck_mach.written_at_loop at h
  have key := loop_ind _ (fun x => ws.val.length - x.2.val)
    (fun x => x.1 = false → ∀ j (hj : j < ws.val.length), j < x.2.val → ws.val[j].loc ≠ .Reg r)
    (fun y => y = false → ∀ j (hj : j < ws.val.length), ws.val[j].loc ≠ .Reg r) ?_ _ _
    (fun _ j _ hj => by simp at hj) h rfl
  · intro w hm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    exact key j hj
  rintro ⟨found, i⟩ inv
  dsimp only at inv ⊢
  unfold certcheck_mach.written_at_loop.body
  constructor
  · intro y hy
    dsimp only at hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · rename_i hge
      have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      have hge' : ¬ i.val < ws.val.length := by simpa [Slice.len] using hge
      exact fun hf j hj => inv hf j hj (by omega)
  · intro x' hx
    dsimp only at hx
    split at hx
    · rename_i hlt
      have hlt' : i.val < ws.val.length := by simpa [Slice.len] using hlt
      obtain ⟨w, h1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hil, rfl⟩ := sidx_ok _ _ _ h1
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨f1, hf1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have := Result.ok_injective hx
      simp only [ControlFlow.cont.injEq] at this
      subst this
      have e2 := add1_ok _ _ hi2
      refine ⟨fun hf j hj hlt2 => ?_, by simp only; omega⟩
      dsimp only at hf hlt2
      subst hf
      cases b with
      | true =>
        simp only [↓reduceIte] at hf1
        exact absurd (Result.ok_injective hf1) (by decide)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hf1
        by_cases hji : j = i.val
        · subst hji
          intro e
          unfold certcheck_mach.write_is_at at hb
          rw [e, BeamcProofs.CertCheck.FinishBarrierRun.loc_eq_reg_self] at hb
          exact absurd (Result.ok_injective hb) (by decide)
        · exact inv (Result.ok_injective hf1) j hj (by omega)
    · simp at hx

/-- **`unwritten_regs` lists bound registers no write names.** -/
theorem unwritten_regs_mem {st : Coh.MState} {ws : Slice opt_verify.seg.Write}
    {sv : alloc.vec.Vec opt_verify.seg.Loc} (h : certcheck_mach.unwritten_regs st ws = ok sv) :
    ∀ l ∈ sv.val, ∃ e ∈ st.regs.val, l = .Reg e.1 ∧ ∀ w ∈ ws.val, w.loc ≠ .Reg e.1 := by
  unfold certcheck_mach.unwritten_regs certcheck_mach.unwritten_regs_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec opt_verify.seg.Loc × Usize) =>
      certcheck_mach.unwritten_regs_loop.body st ws y.1 y.2)
    (fun y => ∀ l ∈ y.1.val, ∃ e ∈ st.regs.val, l = .Reg e.1 ∧ ∀ w ∈ ws.val, w.loc ≠ .Reg e.1)
    (fun o => ∀ l ∈ o.val, ∃ e ∈ st.regs.val, l = .Reg e.1 ∧ ∀ w ∈ ws.val, w.loc ≠ .Reg e.1)
    ?_ ?_ _ _ (by intro l hl; simp [alloc.vec.Vec.new] at hl) h
  · rintro ⟨o, i⟩ y' inv step
    unfold certcheck_mach.unwritten_regs_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨r, x⟩, hr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at e
      subst e
      cases b with
      | true =>
        simp only [↓reduceIte] at ho1
        cases Result.ok_injective ho1
        exact inv
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ho1
        show ∀ l ∈ o1.val, _
        rw [Ssa.push_ok _ _ _ ho1]
        intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · exact inv l hl
        · obtain ⟨hlt, he⟩ := vidx_ok _ _ _ hr
          rw [List.mem_singleton.mp hl]
          exact ⟨(r, x), by rw [he]; exact List.getElem_mem hlt, rfl, written_at_false hb⟩
    · cases Result.ok_injective step
  · rintro ⟨o, i⟩ y' inv step
    unfold certcheck_mach.unwritten_regs_loop.body at step
    try dsimp only at step inv
    split at step
    · obtain ⟨⟨r, x⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact inv

/-- **A collecting barrier's saved locations are callee-saved registers, SP or `ctx`** (x86-64), when
the step's writes name every location `segprod::call_clobbers` writes (`hloc`: `FinishRun`'s writes
have the step's locations) and the walk binds only `reg_roles` registers (`hin`,
`BarNcKeepRun` / `RegsIn.regsIn_run`). -/
theorem savedOk_barrier {st : Coh.MState} {ws : Slice opt_verify.seg.Write}
    {sv : alloc.vec.Vec opt_verify.seg.Loc}
    (hsv : certcheck_mach.unwritten_regs st ws = ok sv)
    {roles : Slice U32} {target : BeamcCore.Opt.Target} {v : alloc.vec.Vec U32}
    {p : mach_verify.segprod.Prod} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {rets : Slice U32}
    {wc : alloc.vec.Vec opt_verify.seg.Write}
    (hri : BeamcCore.CertCheck.mach.reg_info target = ok beamc_core.mach.X86_REGS)
    (hrg : mach_verify.segprod.regs_of beamc_core.mach.X86_REGS = ok p.ri)
    (hv : mach_verify.segprod.reg_roles target = ok v) (hroles : roles.val = v.val)
    (hin : ∀ r y, RegHolds st r y → ∃ q ∈ roles.val, q.val = r)
    (hcc : mach_verify.segprod.call_clobbers p ar rets = ok (wc, ar'))
    (hloc : ∀ w ∈ wc.val, ∃ w' ∈ ws.val, w'.loc = w.loc) :
    ∀ r : U32, certcheck_mach.loc_in (alloc.vec.Vec.deref sv) (.Reg r) = ok true →
      SavedOk Arch.x86 r.val := by
  intro r hr
  have hm : opt_verify.seg.Loc.Reg r ∈ sv.val := by
    have h := loc_in_reg hr
    rwa [BeamcProofs.Ssa.deref_val] at h
  obtain ⟨e, he, hl, hnw⟩ := unwritten_regs_mem hsv _ hm
  cases hl
  obtain ⟨q, hq, hqe⟩ := hin e.1.val e.2.val ⟨e, he, rfl, rfl⟩
  have hqe' : q = e.1 := UScalar.eq_of_val_eq hqe
  subst hqe'
  have hrole := BeamcProofs.CertCheck.BarNcKeep.regRoles_role hri hrg hv _ (hroles ▸ hq)
  have hnw' : ∀ w ∈ wc.val, w.loc ≠ .Reg e.1 := by
    intro w hw hwl
    obtain ⟨w', hw', e'⟩ := hloc w hw
    exact hnw w' hw' (e'.trans hwl)
  obtain ⟨-, hsp, hctx⟩ := ri_x86 hrg
  rcases BeamcProofs.CertCheck.BarNcKeep.unwritten_kept hcc hrole hnw' with h | h | h
  · exact .inl (by
      show e.1.val ∈ ([3, 5, 12] : List Nat)
      rcases h with h | h | h <;> simp [h])
  · exact .inr (.inl (by rw [h, ← hsp]; simp))
  · exact .inr (.inr (by rw [h, ← hctx]; simp))

/-! ## The call's roots -/

/-- The StackMap row of a `CallFunc` with a row is the program's. -/
theorem stackRoots_callFunc {P : Prog} {g : Nat} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hin : MfIn Arch.x86.csrs P g mf) {pc : Nat} {f safepoint : U32}
    (hop : mf.ops.val[pc]? = some (.CallFunc f safepoint))
    (hn : safepoint ≠ opt_verify.seg.NONE) (hl : safepoint.val < mf.safepoints.val.length) :
    P.stackRoots g (pc + 1) =
      some ((mf.safepoints.val[safepoint.val]).roots.val.filterMap (rootAbs Arch.x86.csrs)) := by
  apply hin.roots
  have hv : safepoint.val ≠ 2 ^ 32 - 1 := by
    intro e; apply hn; apply UScalar.eq_of_val_eq; rw [BeamcProofs.CertCheck.SegprodSound.seg_none_val, e]; rfl
  simp only [rootsAfterMf, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hop, hv,
    List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some]

/-- **`ownRoots` at a barrier** whose root list is `call_roots` of the call at `pos`: every `PhysReg`
root of the call's StackMap row is listed. `row`: `CallStackRoots.stackRoots_call`. -/
theorem ownRoots_barrier {P : Prog} {g : Nat} {pos : Usize}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {safepoint : U32}
    (hsp : mach_verify.segprod.call_safepoint mf pos = ok safepoint)
    (hn : safepoint ≠ opt_verify.seg.NONE) (hl : safepoint.val < mf.safepoints.val.length)
    (row : P.stackRoots g (pos.val + 1) =
      some ((mf.safepoints.val[safepoint.val]).roots.val.filterMap (rootAbs Arch.x86.csrs)))
    {p : mach_verify.segprod.Prod} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {sp : I64}
    {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.call_roots p mf ar pos sp = ok (roots, ar'))
    (hf : Framed mf safepoint sp) :
    ∀ r : U32, FLoc.reg r.val ∈ (P.stackRoots g (pos.val + 1)).getD [] →
      opt_verify.seg.Loc.Reg r ∈ roots.val := by
  unfold mach_verify.segprod.call_roots at h
  rw [hsp, bind_ok, ite_eq_right hn] at h
  exact ownRoots_of_row hl row h hn hf

/-! ## `BarSite.keptReg` and `BarSite.csr` -/

/-- **The register half of `BarSite` from the call's return** (`CallContract.CallBack`): the unwritten
registers keep their GC-stable words, and the entry words after the call are the words at the homes.
A runtime call gives the `CallBack` by `rowSat_callBack`; a call of a compiled function
(`CallFunc`, `CallInd`) by its return edge (`Callee.exit_callBack`). `inFrame`: a function that saves a CSR calls
from inside its frame (`GcHome.gc_boundary_entered_saved`). `kept`: a CSR that is no root keeps its word. -/
theorem barSite_regs {W : Type} {arch : Arch} {abi : Abi} {P : Prog} {row : AbiRow} {s s' : State W}
    (cb : CallBack arch abi P row s s')
    (kept : ∀ r ∈ arch.csrs, Loc.reg r ∉ machRoots arch abi P s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites →
      s'.m.regs r = s.m.regs r)
    (inFrame : P.saved arch s.func ≠ [] → s.entered = true)
    {roots saved : Slice opt_verify.seg.Loc} {Zn : Zones}
    {arB : BeamcCore.Opt.ssa_sym.sym.Arena} {stB st' : Coh.MState} {PE : WEnv → Prop}
    (savedOk : ∀ r : U32, certcheck_mach.loc_in saved (.Reg r) = ok true → SavedOk arch r.val)
    (ownRoots : ∀ r : U32, FLoc.reg r.val ∈ (P.stackRoots s.func (s.m.pc + 1)).getD [] →
      opt_verify.seg.Loc.Reg r ∈ roots.val)
    (hm : HomesAt arch P s true Zn arB stB PE) (held : CsrHomesHeld arch arB stB true) :
    SavedKeep (Reads.ofState s.m) (Reads.ofState s'.m) roots saved arB stB ∧
      CsrSite Zn (Reads.ofState s.m) (Reads.ofState s'.m) (homeCsr arch P s') true saved arB stB st'
        PE := by
  refine ⟨savedKeep_of_kept cb.sp cb.ctx kept savedOk ownRoots hm held,
    csrSite_homeCsr hm cb.func cb.sp cb.entered (fun _ => ?_) savedOk⟩
  by_cases h : P.saved arch s.func = []
  · exact .inr h
  · exact .inl (inFrame h)

end BeamcProofs.CertCheck.BarCsrSite

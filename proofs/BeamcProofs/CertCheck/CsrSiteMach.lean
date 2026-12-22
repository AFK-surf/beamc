import BeamcProofs.CertCheck.SegprodGcSite
import BeamcProofs.CertCheck.GcRootsCover
import BeamcProofs.RouteB.Checker.Callee

/-!
# The entry CSR words across a machine collection (CSR-PHYSREG-ROOT; P3)

A caller may keep a heap term in a callee-saved register across a call: its StackMap row then has a
`PhysReg` root. While the callee runs, that word lives at the CSR's **home**: the callee's save slot
once its prologue stored it, else the register (`MachEv.frameLoc`). A collection moves the word
there, so the entry word of the CSR changes. The checker allows it: the leaf `Csr(r)` is not
GC-stable and is carried only at the home (`csr_leaf_kept`, `csr_home_slot`).

`GcMachProd.CsrSite` asks for the entry words after the event, `csrW`. Here `csrW` is
`Callee.homeCsr` of the state after, the word at the home, and nothing is asked of what the
collection did there:

* `csrSite_homeCsr`: `CsrSite`, from the agreement of the checker's homes with the machine's
  (`HomesAt`);
* `savedKeep_of_row`: `SavedKeep` across a collecting row: a callee-saved register that is no root
  of this frame's row and holds a GC-stable word is no machine root, so the row keeps it. It needs
  **CSR-HOMES-HELD** (`CsrHomesHeld`): a register that is the home of its CSR holds `Csr(r)`.
  The checker refuses a collection where it fails (`csr_homes_ok`, before each collection);
  `CsrHomesOk.csrHomesHeld_applyGc` / `csrHomesHeld_barrier` give `CsrHomesHeld` from the acceptance.
  Without it a callee-saved register the
  function never saves, read before a collection, would get a `Fresh` node, which is GC-stable and
  is kept, while the collector may move the register;
* `savedKeep_of_keep`: the same across a row that does not collect (no premise on the homes).

That a CSR which is no root of the caller keeps its entry word is not needed here; it is
`Callee.csr_callBack`, for the callee's exit.
-/

namespace BeamcProofs.CertCheck.CsrSiteMach

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Collect
open BeamcProofs.CertCheck.ApplyGc (HomeNone)
open BeamcProofs.CertCheck.WalkGcStep
open BeamcProofs.CertCheck.GcMachProd
open BeamcProofs.CertCheck.SegprodGcSite
open BeamcProofs.CertCheck.Region (Zones)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type}

/-- The register is the home of CSR `r` in `s`: the frame is not up, or its function does not save
`r`. -/
def RegHome (arch : Arch) (P : Prog) (s : State W) (r : Nat) : Prop :=
  s.entered = true → saveSlot arch P s.func (s.m.regs arch.spReg) r = none

theorem homeCsr_reg {arch : Arch} {P : Prog} {s : State W} {r : Nat} (h : RegHome arch P s r) :
    homeCsr arch P s r = s.m.regs r := by
  unfold homeCsr
  by_cases he : s.entered = true
  · simp [frameLoc, youngerFrames, he, h he, State.read]
  · simp [frameLoc, youngerFrames, he, State.read]

theorem homeCsr_slot {arch : Arch} {P : Prog} {s : State W} {r : Nat} {a : BitVec 64}
    (he : s.entered = true) (h : saveSlot arch P s.func (s.m.regs arch.spReg) r = some a) :
    homeCsr arch P s r = s.m.mem.read64 a := by
  simp [homeCsr, frameLoc, youngerFrames, he, h, State.read]

/-- **The checker's CSR homes are the machine's** at a collection whose base is `(ar1, st1)`, `en`
its frame bit: the CSRs with no home slot are those whose home is the register (SEGPROD-GROW-UNENTERED:
`GcHome.gc_home_inside` / `gc_home_growth` / `gc_home_nosave`), and a home slot is the save slot of
a frame that is up (`GcHome.gc_boundary_entered_saved`, CHECKMACH-CSR-SLOTS and `spImm_addr_coh`).
`en` is not `s.entered`: a function without a frame collects at `en = true` and is never entered
(`homesAt_nosave`). -/
structure HomesAt (arch : Arch) (P : Prog) (s : State W) (en : Bool) (Zn : Zones) (ar1 : Arena)
    (st1 : Coh.MState) (PE : WEnv → Prop) : Prop where
  reg : ∀ r : U32, r.val ∈ arch.csrs → (HomeNone st1 r en ↔ RegHome arch P s r.val)
  slot : ∀ E ρ φ, Coh Zn (Reads.ofState s.m) ar1 st1 E ρ φ → PE E → ∀ r a : U32,
    certcheck_mach.csr_home_slot st1 r en = ok a → a ≠ ssa_sym.sym.NONE →
    r.val < 256 ∧ s.entered = true ∧ saveSlot arch P s.func (s.m.regs arch.spReg) r.val = some (ρ a.val)

/-- No CSR has a home slot when the function's table is empty. -/
theorem homeNone_nil {st : Coh.MState} (h : st.csr_homes.val = []) (r : U32) (en : Bool) :
    HomeNone st r en := by
  unfold HomeNone certcheck_mach.csr_home_slot
  split
  · unfold certcheck_mach.csr_home_slot_loop
    rw [loop.eq_1]
    simp [certcheck_mach.csr_home_slot_loop.body, alloc.vec.Vec.len, h]
  · rfl

/-- **A function that saves no CSR**, with a frame or not, at either frame bit: every CSR's home is
its register (the `en = true` collection of a frameless function, where `s.entered = false`; B on
`4c8708c68`). -/
theorem homesAt_nosave {arch : Arch} {P : Prog} {s : State W} (en : Bool) {Zn : Zones} {ar1 : Arena}
    {st1 : Coh.MState} {PE : WEnv → Prop} (hs : P.saved arch s.func = [])
    (hh : st1.csr_homes.val = []) : HomesAt arch P s en Zn ar1 st1 PE where
  reg r _ := ⟨fun _ _ => by simp [saveSlot, hs], fun _ => homeNone_nil hh r en⟩
  slot E ρ φ _ _ r a hr hne := by
    have hn : certcheck_mach.csr_home_slot st1 r en = ok ssa_sym.sym.NONE := homeNone_nil hh r en
    rw [hn] at hr
    exact absurd (Result.ok_injective hr).symm hne

/-- **CSR-HOMES-HELD**, the register half (what `SavedKeep` reads): a bound callee-saved register
that is the home of its CSR holds the entry word `Csr(r)`. The checker's
`csr_homes_ok` refuses a collection without it; proved from its acceptance in `CsrHomesOk.lean`. -/
def CsrHomesHeld (arch : Arch) (ar1 : Arena) (st1 : Coh.MState) (en : Bool) : Prop :=
  ∀ e ∈ st1.regs.val, e.1.val ∈ arch.csrs → HomeNone st1 e.1 en →
    ∃ k, k.val = e.1.val ∧ (wArena ar1)[e.2.val]? = some (.Csr k)

/-- **What a saved location of a collection may be**: a callee-saved register, SP or `ctx`. An inline
`Gc` step's are the callee-saved ones (`with_csrs []`); a barrier's are the bound registers it does
not write, which include SP and `ctx` (`BarCsrSite.savedOk_barrier`). -/
def SavedOk (arch : Arch) (r : Nat) : Prop := r ∈ arch.csrs ∨ r = arch.spReg ∨ r = arch.ctxReg

theorem savedCsrs_sub : ∀ (csrs : List Nat) (mask r : Nat), r ∈ savedCsrs csrs mask → r ∈ csrs := by
  intro csrs
  induction csrs with
  | nil => intro mask r h; simp [savedCsrs] at h
  | cons c cs ih =>
    intro mask r h
    simp only [savedCsrs, List.mem_append] at h
    rcases h with h | h
    · split at h
      · rw [List.mem_singleton.mp h]; exact List.mem_cons_self
      · cases h
    · exact List.mem_cons_of_mem _ (ih _ _ h)

/-- A register that is not callee-saved has no save slot: it is its own home. -/
theorem regHome_of_not_csr {arch : Arch} {P : Prog} {s : State W} {r : Nat} (h : r ∉ arch.csrs) :
    RegHome arch P s r := by
  intro _
  have hn : r ∉ P.saved arch s.func := fun hm => h (savedCsrs_sub _ _ _ hm)
  simp [saveSlot, List.idxOf?_eq_none_iff, hn]

/-- **`CsrSite` with the words at the homes after the event.** `up` / `down`: the frame is up after
the event as before it, except that a function that saves nothing may be marked entered on the way
back from a call (`CallBack.entered`), which moves no home. -/
theorem csrSite_homeCsr {arch : Arch} {P : Prog} {s s' : State W} {en : Bool} {Zn : Zones}
    {ar1 : Arena} {st1 st' : Coh.MState} {PE : WEnv → Prop}
    {saved : Slice opt_verify.seg.Loc}
    (hm : HomesAt arch P s en Zn ar1 st1 PE)
    (hfn : s'.func = s.func) (hsp : s'.m.regs arch.spReg = s.m.regs arch.spReg)
    (up : s.entered = true → s'.entered = true)
    (down : s'.entered = true → s.entered = true ∨ P.saved arch s.func = [])
    (savedCsr : ∀ r : U32, certcheck_mach.loc_in saved (.Reg r) = ok true → SavedOk arch r.val) :
    CsrSite Zn (Reads.ofState s.m) (Reads.ofState s'.m) (homeCsr arch P s') en saved ar1 st1 st'
      PE where
  reg e _ k _ hid hnone hs := by
    have hv : e.1.val = k.val := by rw [hid]; simp
    have hr : RegHome arch P s' e.1.val := by
      by_cases hcsr : e.1.val ∈ arch.csrs
      swap
      · exact regHome_of_not_csr hcsr
      have h := (hm.reg e.1 hcsr).mp hnone
      intro he
      rw [hfn, hsp]
      rcases down he with he | hs
      · exact h he
      · simp [saveSlot, hs]
    rw [← hv, homeCsr_reg hr]
    rfl
  home E ρ φ hc hP e _ r hr hne _ := by
    obtain ⟨h256, hent, hsl⟩ := hm.slot E ρ φ hc hP r e.1 hr hne
    have hv : (UScalar.cast .U8 r : U8).val = r.val := by
      simp [UScalar.cast_val_eq]; omega
    rw [hv, homeCsr_slot (a := ρ e.1.val) (up hent) (by rw [hfn, hsp]; exact hsl)]
    rfl

/-- **A register is a machine root only as this frame's own `PhysReg` root, or as the home of a
caller's.** -/
theorem reg_root {arch : Arch} {abi : Abi} {P : Prog} {s : State W} {k liveX : Nat}
    {written : CtxField → Bool} {r : Nat}
    (h : Loc.reg r ∈ machRoots arch abi P s k liveX written) :
    FLoc.reg r ∈ (P.stackRoots s.func k).getD [] ∨ RegHome arch P s r := by
  simp only [machRoots, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter] at h
  rcases h with ((⟨x, hx, hxe⟩ | ⟨⟨fr, j⟩, -, x, -, hxe⟩) | ⟨f, -, hfe⟩) | ⟨i, -, hie⟩
  · cases x with
    | reg r' => cases hxe; exact .inl hx
    | slot off => cases hxe
  · cases x with
    | slot off => cases hxe
    | reg r' =>
      simp only [frameLoc] at hxe
      split at hxe
      · cases hxe
      · rename_i hn
        cases hxe
        refine .inr fun he => ?_
        rw [List.findSome?_eq_none_iff] at hn
        exact hn (s.func, s.m.regs arch.spReg) (by simp [youngerFrames, he])
  · cases hfe
  · cases hie

/-- **`SavedKeep` across a collecting call**, from what the call keeps: SP, `ctx`, and a
callee-saved register that is no machine root (`csrKept`). `ownRoots`: the producer lists every
`PhysReg` root of this call's row (GC-ROOTS-COVER, `GcRootsCover.ownRoots_callRt`, a barrier's
`BarCsrSite.ownRoots_barrier`); `held`: CSR-HOMES-HELD. -/
theorem savedKeep_of_kept {arch : Arch} {abi : Abi} {P : Prog} {s s' : State W} {liveX : Nat}
    {written : CtxField → Bool}
    (hspk : s'.m.regs arch.spReg = s.m.regs arch.spReg)
    (hctxk : s'.m.regs arch.ctxReg = s.m.regs arch.ctxReg)
    (csrKept : ∀ r ∈ arch.csrs, Loc.reg r ∉ machRoots arch abi P s (s.m.pc + 1) liveX written →
      s'.m.regs r = s.m.regs r)
    {roots saved : Slice opt_verify.seg.Loc} {en : Bool} {Zn : Zones} {ar1 : Arena}
    {st1 : Coh.MState} {PE : WEnv → Prop}
    (savedCsr : ∀ r : U32, certcheck_mach.loc_in saved (.Reg r) = ok true → SavedOk arch r.val)
    (ownRoots : ∀ r : U32, FLoc.reg r.val ∈ (P.stackRoots s.func (s.m.pc + 1)).getD [] →
      opt_verify.seg.Loc.Reg r ∈ roots.val)
    (hm : HomesAt arch P s en Zn ar1 st1 PE) (held : CsrHomesHeld arch ar1 st1 en) :
    SavedKeep (Reads.ofState s.m) (Reads.ofState s'.m) roots saved ar1 st1 := by
  intro e he hs hnr hst
  rcases savedCsr _ hs with hcsr | hr | hr
  rotate_left
  · show s'.m.regs e.1.val = s.m.regs e.1.val
    rw [hr]; exact hspk
  · show s'.m.regs e.1.val = s.m.regs e.1.val
    rw [hr]; exact hctxk
  refine csrKept _ hcsr fun hroot => ?_
  rcases reg_root hroot with h | h
  · exact GcRootsCover.loc_in_false hnr (ownRoots _ h)
  · obtain ⟨k, -, hk⟩ := held e he hcsr ((hm.reg _ hcsr).mpr h)
    obtain ⟨w, hw, -, -, -, hc'⟩ := hst _ .refl
    rw [hk] at hw; cases hw; simp [isCsr] at hc'

/-- **`SavedKeep` across a collecting row** that resumes at the next op (an inline `CallRt`). -/
theorem savedKeep_of_row {arch : Arch} {abi : Abi} {P : Prog}
    {runtime : BeamcProofs.Spec.Runtime W}
    {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId →
      List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop}
    {row : AbiRow} {s s' : State W} {tr : BeamcProofs.Spec.Trace}
    (sat : RowSat arch abi P runtime signals row s tr s')
    (hc : row.collects = true) (hres : row.resumes = .next) (hws : row.writtenSlots s.m = [])
    (xg : row.TouchesBuf abi s.m → XExtraSep abi P s)
    {roots saved : Slice opt_verify.seg.Loc} {en : Bool} {Zn : Zones} {ar1 : Arena}
    {st1 : Coh.MState} {PE : WEnv → Prop}
    (savedCsr : ∀ r : U32, certcheck_mach.loc_in saved (.Reg r) = ok true → SavedOk arch r.val)
    (ownRoots : ∀ r : U32, FLoc.reg r.val ∈ (P.stackRoots s.func (s.m.pc + 1)).getD [] →
      opt_verify.seg.Loc.Reg r ∈ roots.val)
    (hm : HomesAt arch P s en Zn ar1 st1 PE) (held : CsrHomesHeld arch ar1 st1 en) :
    SavedKeep (Reads.ofState s.m) (Reads.ofState s'.m) roots saved ar1 st1 := by
  obtain ⟨hspk, hctxk, -, -, -, hcol⟩ := rowSat_frame sat hres hws xg
  simp only [hc, ↓reduceIte] at hcol
  exact savedKeep_of_kept hspk hctxk hcol.2.2 savedCsr ownRoots hm held

/-- **`SavedKeep` across a row that does not collect** (`GrowStack`): it keeps every CSR. -/
theorem savedKeep_of_keep {arch : Arch} {abi : Abi} {P : Prog}
    {runtime : BeamcProofs.Spec.Runtime W}
    {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId →
      List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop}
    {row : AbiRow} {s s' : State W} {tr : BeamcProofs.Spec.Trace}
    (sat : RowSat arch abi P runtime signals row s tr s')
    (hc : row.collects = false) (hres : row.resumes = .next) (hws : row.writtenSlots s.m = [])
    (xg : row.TouchesBuf abi s.m → XExtraSep abi P s)
    {roots saved : Slice opt_verify.seg.Loc} {ar1 : Arena} {st1 : Coh.MState}
    (savedCsr : ∀ r : U32, certcheck_mach.loc_in saved (.Reg r) = ok true → SavedOk arch r.val) :
    SavedKeep (Reads.ofState s.m) (Reads.ofState s'.m) roots saved ar1 st1 := by
  intro e _ hs _ _
  obtain ⟨hspk, hctxk, -, -, -, hcol⟩ := rowSat_frame sat hres hws xg
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hcol
  show s'.m.regs e.1.val = s.m.regs e.1.val
  rcases savedCsr _ hs with hcsr | hr | hr
  · exact hcol.1 _ hcsr
  · rw [hr]; exact hspk
  · rw [hr]; exact hctxk

end BeamcProofs.CertCheck.CsrSiteMach

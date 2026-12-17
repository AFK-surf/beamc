import BeamcProofs.RouteB.Checker.Callee
import BeamcProofs.Sim.F0.Moves
import BeamcProofs.Sim.MachToIsa.AbiReal
import BeamcProofs.Sim.MachEvFrameChain

/-! # CALLEE-REAL-WITNESS `CALLPOST`: the machine side of the call edge (LV)

`CalleeObligations.entry` (`Callee.lean`) asks, of the call edge `s → s₁` out of a call site of a
caller meeting `Pre`, the callee invariant at `s₁`: the pushed frame (return op `s.m.pc + 1`, SP at
the call's SP less the return address), what the callee has kept so far (`SoFar`, seen with the
frame not yet up), and the callee's walk. This file is the machine part: the frame the edge pushes
and the callee entering with its frame down. The register roles it needs are `ArchCall`.
-/

namespace BeamcProofs.RouteB.Checker.CalleeCallPost

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.Callee

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {tbl : MachEv.AbiTable W} {runtime : Runtime W}

/-- **The register roles at a call edge**: SP is no C-argument / x-entry scratch register (an
indirect call's x-entry keeps it). -/
structure ArchCall (arch : MachEv.Arch) : Prop where
  spArgs : arch.spReg ∉ arch.cArgs
  spX1 : arch.spReg ≠ arch.xScratch
  spX2 : arch.spReg ≠ arch.xScratch2

/-- **The call edge pushes the caller's frame at the call's SP less the return address and enters
the callee with its frame down.** -/
theorem callEdge_frames (ac : ArchCall arch) {s s₁ : State W} (site : CallSite prog tbl s)
    (e : MachEvStep arch abi prog tbl runtime s [] s₁) :
    s₁.frames = ⟨s.func, s.m.pc + 1, s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush⟩ ::
      s.frames ∧ s₁.entered = false := by
  have nl : ∀ ops m', prog.funcs[s.func]? = some ops → MachStep ops s.m m' → False := by
    intro ops m' hops ms
    rcases site with ⟨f, sp, hop, -⟩ | ⟨r, sp, hop⟩ <;>
      (cases ms <;> simp_all [MachEv.Prog.opAt])
  cases e with
  | localOp _ hops ms _ => exact (nl _ _ hops ms).elim
  | rtCall _ hc =>
    exfalso
    rcases site with ⟨f, sp, hop, hth⟩ | ⟨r, sp, hop⟩
    · simp [MachEv.AbiTable.calleeAt, hop, hth] at hc
    · simp [MachEv.AbiTable.calleeAt, hop] at hc
  | callFunc _ _ _ _ _ hcp =>
    refine ⟨?_, rfl⟩
    simp only [List.cons.injEq, and_true]
    rw [hcp.1]
  | callInd _ _ _ _ _ hcp hxe =>
    refine ⟨?_, rfl⟩
    simp only [List.cons.injEq, and_true]
    rw [hxe.2.2.1 arch.spReg (fun h => ac.spArgs (List.mem_of_mem_take h)) (fun _ => ac.spX1)
      (fun _ => ac.spX2), hcp.1]
  | _ => exfalso; rcases site with ⟨f, sp, hop, -⟩ | ⟨r, sp, hop⟩ <;> simp_all


/-- **A caller level's root lives at the same place seen from the entered-but-not-yet-framed
callee** (`lvlLoc … u 1 i` = `lvlLoc … s 0 i`): the pushed frame's body SP is the caller's SP, and
the younger frames seen from the callee are the caller's (the caller entered, the callee not). -/
theorem lvlLoc_call {s u : State W}
    (hfr : u.frames = ⟨s.func, s.m.pc + 1, s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush⟩ ::
      s.frames)
    (sen : s.entered = true) (uen : u.entered = false) (i : Nat) (x : FLoc) :
    lvlLoc arch prog u 1 i x = lvlLoc arch prog s 0 i x := by
  have hsp : s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush + BitVec.ofNat 64 arch.raPush =
      s.m.regs arch.spReg := BitVec.sub_add_cancel _ _
  cases i with
  | zero =>
    simp only [lvlLoc, Nat.zero_add, Nat.add_zero, one_ne_zero, if_false, ↓reduceIte, Nat.sub_self,
      hfr, List.getElem?_cons_zero, Option.map_some, Option.getD_some, hsp]
    cases x with
    | slot off => rfl
    | reg r => simp [frameLoc, youngerFrames, uen, FLoc.at]
  | succ k =>
    simp only [lvlLoc, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.succ_ne_zero, false_and,
      if_false, ↓reduceIte, Nat.add_sub_cancel, hfr, List.getElem?_cons_succ]
    cases x with
    | slot off => rfl
    | reg r =>
      have hy : youngerFrames arch u (k + 1) = youngerFrames arch s k := by
        simp [youngerFrames, hfr, uen, sen, List.take_succ_cons, List.reverse_cons, hsp]
      simp only [frameLoc, hy, Nat.add_zero, Nat.add_sub_cancel]


/-- A CSR's home in a callee whose frame is not up is its register. -/
theorem homeCsr_down {u : State W} (hu : u.entered = false) (r : Nat) :
    homeCsr arch prog u r = u.m.regs r := by
  simp [homeCsr, frameLoc, youngerFrames, hu, State.read]

/-- **`SoFar` at the callee's entry** (`CalleeInv`'s second conjunct, frame down), from what the
call edge keeps: `ctx`, the process, the heap view, the caller's live stack, every caller level's
root word, the caller's CSRs and the stack limit. The machine facts are discharged from `CallPost`
/ `XEntryPost` with `Separated` (`CALLPOST-KEEP`, LV). -/
theorem soFar_entry {s u : State W}
    (hfr : u.frames = ⟨s.func, s.m.pc + 1, s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush⟩ ::
      s.frames)
    (sen : s.entered = true) (uen : u.entered = false)
    (hctx : u.m.regs arch.ctxReg = s.m.regs arch.ctxReg) (hproc : u.proc = s.proc)
    (hheap : heapView arch prog u = heapView arch prog s)
    (hstack : ∀ a, InStack arch s a → a % 8 = 0 →
      u.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a))
    (hread : ∀ i x, i ≤ s.frames.length → x ∈ rowAt prog s i →
      u.read (lvlLoc arch prog s 0 i x) = s.read (lvlLoc arch prog s 0 i x))
    (hcsr : ∀ r ∈ arch.csrs, u.m.regs r = s.m.regs r)
    (hslim : StackLim abi s u) :
    SoFar arch abi prog s u where
  ctx := hctx
  ctxAddr := by rw [hproc]
  stack := fun a ha h8 => .inl (hstack a ha h8)
  roots := fun i x v hi hx hr => by
    rw [lvlLoc_call hfr sen uen, hheap, hread i x hi hx]; exact hr
  procs := by
    rw [hheap, hproc]
    exact ⟨⟨le_rfl, fun i w v h hr => ⟨w, h, hr⟩⟩, ⟨le_rfl, fun i w v h hr => ⟨w, h, hr⟩⟩,
      ⟨le_rfl, fun i w v h hr => ⟨w, h, hr⟩⟩, ⟨le_rfl, fun i w v h hr => ⟨w, h, hr⟩⟩⟩
  csr := fun r hr _ => by rw [homeCsr_down uen]; exact hcsr r hr
  slim := hslim


/-- A register the call edge keeps: no havoc, SP, return-address, C-argument or x-entry scratch
register. -/
def KeepReg (arch : MachEv.Arch) (r : Nat) : Prop :=
  r ∉ arch.havoc ∧ r ≠ arch.spReg ∧ arch.raReg ≠ some r ∧ r ∉ arch.cArgs ∧ r ≠ arch.xScratch ∧
    r ≠ arch.xScratch2

/-- **What the call edge keeps outside memory**: the process, the stack bounds, the kept registers;
the callee enters with its frame down. -/
theorem callEdge_keep {s s₁ : State W} (site : CallSite prog tbl s)
    (e : MachEvStep arch abi prog tbl runtime s [] s₁) :
    s₁.proc = s.proc ∧ s₁.stackLo = s.stackLo ∧ s₁.stackTop = s.stackTop ∧ s₁.entered = false ∧
      ∀ r, KeepReg arch r → s₁.m.regs r = s.m.regs r := by
  have nl : ∀ ops m', prog.funcs[s.func]? = some ops → MachStep ops s.m m' → False := by
    intro ops m' hops ms
    rcases site with ⟨f, sp, hop, -⟩ | ⟨r, sp, hop⟩ <;>
      (cases ms <;> simp_all [MachEv.Prog.opAt])
  cases e with
  | localOp _ hops ms _ => exact (nl _ _ hops ms).elim
  | rtCall _ hc =>
    exfalso
    rcases site with ⟨f, sp, hop, hth⟩ | ⟨r, sp, hop⟩
    · simp [MachEv.AbiTable.calleeAt, hop, hth] at hc
    · simp [MachEv.AbiTable.calleeAt, hop] at hc
  | callFunc _ _ _ _ _ hcp =>
    exact ⟨rfl, rfl, rfl, rfl, fun r hk => hcp.2.2.1 r hk.1 hk.2.1 hk.2.2.1⟩
  | callInd _ _ _ _ _ hcp hxe =>
    refine ⟨rfl, rfl, rfl, rfl, fun r hk => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hk
    rw [hxe.2.2.1 r (fun h => h4 (List.mem_of_mem_take h)) (fun _ => h5) (fun _ => h6)]
    exact hcp.2.2.1 r h1 h2 h3
  | _ => exfalso; rcases site with ⟨f, sp, hop, -⟩ | ⟨r, sp, hop⟩ <;> simp_all


theorem read64_foldl_write64 (a : BitVec 64) (addr : Nat → BitVec 64) (val : Nat → BitVec 64) :
    ∀ (L : List Nat) (m : Memory), (∀ j ∈ L, BeamcProofs.Sim.F0.Apart8 a (addr j)) →
      (L.foldl (fun mem j => mem.write64 (addr j) (val j)) m).read64 a = m.read64 a := by
  intro L
  induction L with
  | nil => intro m _; rfl
  | cons j L ih =>
    intro m h
    simp only [List.foldl_cons]
    rw [ih _ (fun k hk => h k (List.mem_cons_of_mem _ hk)),
      BeamcProofs.Sim.F0.read64_write64_apart _ _ _ _ (h j List.mem_cons_self)]

/-- **What the call edge does to memory**: a word apart from the return-address slot (below the
caller's SP, when the return address is pushed) and from the x-entry's x-register stores (an
indirect call) reads the same. -/
theorem callEdge_read {s s₁ : State W} (site : CallSite prog tbl s)
    (e : MachEvStep arch abi prog tbl runtime s [] s₁) (a : BitVec 64)
    (hra : arch.raReg = none →
      BeamcProofs.Sim.F0.Apart8 a (s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush))
    (hx : ∀ j, j < abi.xMax →
      BeamcProofs.Sim.F0.Apart8 a (xAddr abi s.proc.ctxAddr (ctxWord abi s .xExtra) j)) :
    s₁.m.mem.read64 a = s.m.mem.read64 a := by
  have post : ∀ {env : MachConsts} {m' : MState}, CallPost arch (prog.retAddr s.func (s.m.pc + 1)) s.m env m' →
      m'.mem.read64 a = s.m.mem.read64 a := by
    intro env m' hcp
    obtain ⟨-, hm, -⟩ := hcp
    revert hm
    cases hr : arch.raReg with
    | some r => intro hm; rw [hm.2]
    | none => intro hm; rw [hm]; exact BeamcProofs.Sim.F0.read64_write64_apart _ _ _ _ (hra hr)
  have nl : ∀ ops m', prog.funcs[s.func]? = some ops → MachStep ops s.m m' → False := by
    intro ops m' hops ms
    rcases site with ⟨f, sp, hop, -⟩ | ⟨r, sp, hop⟩ <;>
      (cases ms <;> simp_all [MachEv.Prog.opAt])
  cases e with
  | localOp _ hops ms _ => exact (nl _ _ hops ms).elim
  | rtCall _ hc =>
    exfalso
    rcases site with ⟨f, sp, hop, hth⟩ | ⟨r, sp, hop⟩
    · simp [MachEv.AbiTable.calleeAt, hop, hth] at hc
    · simp [MachEv.AbiTable.calleeAt, hop] at hc
  | callFunc _ _ _ _ _ hcp => exact post hcp
  | callInd _ _ _ _ _ hcp hxe =>
    obtain ⟨hn, -, -, -, hmem, -⟩ := hxe
    show _ = _
    rw [hmem, xentryMem, read64_foldl_write64 a _ _ _ _ (fun j hj => hx _ (by
      have := List.mem_range.mp hj; omega)), post hcp]
  | _ => exfalso; rcases site with ⟨f, sp, hop, -⟩ | ⟨r, sp, hop⟩ <;> simp_all


/-- **The call edge keeps the caller's live stack** (`SoFar.stack`): a word in `[SP, stackTop)` is
apart from the return-address slot (below SP; `raPush ≥ 8` when it is pushed) and from the x-entry's
stores (`ctx` words, outside the stack by `Separated`; the overflow buffer, below `stackLo` by
`XExtraPlaced`). -/
theorem callEdge_stackWord {s s₁ : State W} (site : CallSite prog tbl s)
    (e : MachEvStep arch abi prog tbl runtime s [] s₁)
    (sep : Separated arch abi s) (xp : XExtraPlaced abi s)
    (hra8 : arch.raReg = none → 8 ≤ arch.raPush)
    (hlo : s.stackLo.toNat + arch.raPush ≤ (s.m.regs arch.spReg).toNat)
    (a : Nat) (ha : InStack arch s a) :
    s₁.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) := by
  have htop : s.stackTop.toNat < 2 ^ 64 := s.stackTop.isLt
  obtain ⟨hsa, hat⟩ := ha
  have han : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine callEdge_read site e _ (fun hr => ?_) (fun j hj => ?_)
  · have h8 := hra8 hr
    have hsp := (s.m.regs arch.spReg).isLt
    have hb : (s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush).toNat =
        (s.m.regs arch.spReg).toNat - arch.raPush := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := arch.raPush) (by omega)]
      omega
    exact BeamcProofs.Sim.F0.apart_of_sep (.inr (by rw [hb, han]; omega)) (by rw [han]; omega)
      (by rw [hb]; omega)
  · obtain ⟨hlo', -, -⟩ := xp
    unfold xAddr
    split
    · rename_i hjx
      obtain ⟨hw, -, hst⟩ := sep.2.2 (.xReg j) hjx
      refine BeamcProofs.Sim.F0.apart_of_sep ?_ (by rw [han]; omega) hw
      rcases hst with h | h <;> (rw [han]; omega)
    · rename_i hjx
      have hcap : xExtraCap abi = abi.xMax - abi.xRegs := rfl
      have hlt : (ctxWord abi s .xExtra).toNat + 8 * (j - abi.xRegs) + 8 ≤ s.stackLo.toNat := by
        rw [hcap] at hlo'; omega
      have hx : (ctxWord abi s .xExtra + BitVec.ofNat 64 (8 * (j - abi.xRegs))).toNat =
          (ctxWord abi s .xExtra).toNat + 8 * (j - abi.xRegs) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * (j - abi.xRegs)) (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      exact BeamcProofs.Sim.F0.apart_of_sep (.inr (by rw [hx, han]; omega)) (by rw [han]; omega)
        (by rw [hx]; omega)


/-- The call edge's room for the return address above `stackLo` (both call rules check it). -/
theorem callEdge_lo {s s₁ : State W} (site : CallSite prog tbl s)
    (e : MachEvStep arch abi prog tbl runtime s [] s₁) :
    s.stackLo.toNat + arch.raPush ≤ (s.m.regs arch.spReg).toNat := by
  have nl : ∀ ops m', prog.funcs[s.func]? = some ops → MachStep ops s.m m' → False := by
    intro ops m' hops ms
    rcases site with ⟨f, sp, hop, -⟩ | ⟨r, sp, hop⟩ <;>
      (cases ms <;> simp_all [MachEv.Prog.opAt])
  cases e with
  | localOp _ hops ms _ => exact (nl _ _ hops ms).elim
  | rtCall _ hc =>
    exfalso
    rcases site with ⟨f, sp, hop, hth⟩ | ⟨r, sp, hop⟩
    · simp [MachEv.AbiTable.calleeAt, hop, hth] at hc
    · simp [MachEv.AbiTable.calleeAt, hop] at hc
  | callFunc _ _ _ _ hl _ => exact hl
  | callInd _ _ _ _ hl _ _ => exact hl
  | _ => exfalso; rcases site with ⟨f, sp, hop, -⟩ | ⟨r, sp, hop⟩ <;> simp_all

/-- **The call edge keeps the heap view**: the young generation is apart from the return-address
slot (in the stack) and from the x-entry's stores (`ctx` words, the overflow buffer), by
`Separated` / `XExtraPlaced`; the heap register, the process and the constants are kept. -/
theorem callEdge_heapView {s s₁ : State W} (site : CallSite prog tbl s)
    (e : MachEvStep arch abi prog tbl runtime s [] s₁)
    (sep : Separated arch abi s) (xp : XExtraPlaced abi s)
    (hra8 : arch.raReg = none → 8 ≤ arch.raPush)
    (hspTop : (s.m.regs arch.spReg).toNat ≤ s.stackTop.toNat)
    (hk : KeepReg arch arch.heapReg) :
    heapView arch prog s₁ = heapView arch prog s := by
  obtain ⟨hproc, -, -, -, hreg⟩ := callEdge_keep site e
  have hlo := callEdge_lo site e
  have hh := hreg _ hk
  obtain ⟨hhl, hsg, hctx⟩ := sep
  obtain ⟨hxlo, hxg, -⟩ := xp
  unfold heapView
  rw [hproc, hh]
  congr 1
  funext a
  split
  · rename_i hy
    obtain ⟨hy1, hy2⟩ := hy
    unfold Memory.words
    split
    · rename_i ha
      obtain ⟨-, ha64⟩ := ha
      have han : (BitVec.ofNat 64 a).toNat = a := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ha64
      rw [callEdge_read site e _ (fun hr => ?_) (fun j hj => ?_)]
      · have h8 := hra8 hr
        have hsp := (s.m.regs arch.spReg).isLt
        have hb : (s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush).toNat =
            (s.m.regs arch.spReg).toNat - arch.raPush := by
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := arch.raPush) (by omega)]
          omega
        refine BeamcProofs.Sim.F0.apart_of_sep ?_ (by rw [han]; omega) (by rw [hb]; omega)
        rw [han, hb]
        rcases hsg with h | h <;> omega
      · unfold xAddr
        split
        · rename_i hjx
          obtain ⟨hw, hyg, -⟩ := hctx (.xReg j) hjx
          refine BeamcProofs.Sim.F0.apart_of_sep ?_ (by rw [han]; omega) hw
          rw [han]; rcases hyg with h | h <;> omega
        · rename_i hjx
          have hcap : xExtraCap abi = abi.xMax - abi.xRegs := rfl
          have hlt : (ctxWord abi s .xExtra).toNat + 8 * (j - abi.xRegs) + 8 ≤ s.stackLo.toNat := by
            rw [hcap] at hxlo; omega
          have hx : (ctxWord abi s .xExtra + BitVec.ofNat 64 (8 * (j - abi.xRegs))).toNat =
              (ctxWord abi s .xExtra).toNat + 8 * (j - abi.xRegs) := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (a := 8 * (j - abi.xRegs)) (by omega)]
            exact Nat.mod_eq_of_lt (by omega)
          refine BeamcProofs.Sim.F0.apart_of_sep ?_ (by rw [han]; omega) (by rw [hx]; omega)
          rw [han, hx]; rcases hxg with h | h <;> omega
    · rfl
  · rfl


/-- **The call edge keeps a real `ctx` word** apart from the `ctx` x registers (the x-entry's
stores): it is outside the stack (`Separated`) and the overflow buffer (`XExtraPlaced`). -/
theorem callEdge_ctxWord {s s₁ : State W} (site : CallSite prog tbl s)
    (e : MachEvStep arch abi prog tbl runtime s [] s₁)
    (sep : Separated arch abi s) (xp : XExtraPlaced abi s)
    (hra8 : arch.raReg = none → 8 ≤ arch.raPush)
    (hspTop : (s.m.regs arch.spReg).toNat ≤ s.stackTop.toNat)
    (f : CtxField) (hf : CtxReal abi f)
    (hfx : ∀ j, j < abi.xRegs → BeamcProofs.Sim.F0.Apart8
      (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f))
      (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff (.xReg j)))) :
    ctxWord abi s₁ f = ctxWord abi s f := by
  obtain ⟨hproc, -, -, -, -⟩ := callEdge_keep site e
  have hlo := callEdge_lo site e
  obtain ⟨hw, -, hst⟩ := sep.2.2 f hf
  obtain ⟨hxlo, -, hxc⟩ := xp
  unfold ctxWord
  rw [hproc]
  refine callEdge_read site e _ (fun hr => ?_) (fun j hj => ?_)
  · have h8 := hra8 hr
    have hsp := (s.m.regs arch.spReg).isLt
    have hb : (s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush).toNat =
        (s.m.regs arch.spReg).toNat - arch.raPush := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := arch.raPush) (by omega)]
      omega
    refine BeamcProofs.Sim.F0.apart_of_sep ?_ hw (by rw [hb]; omega)
    rw [hb]; rcases hst with h | h <;> omega
  · unfold xAddr
    split
    · rename_i hjx; exact hfx j hjx
    · rename_i hjx
      have hcap : xExtraCap abi = abi.xMax - abi.xRegs := rfl
      have hlt : (ctxWord abi s .xExtra).toNat + 8 * (j - abi.xRegs) + 8 ≤ s.stackLo.toNat := by
        rw [hcap] at hxlo; omega
      have hx : (ctxWord abi s .xExtra + BitVec.ofNat 64 (8 * (j - abi.xRegs))).toNat =
          (ctxWord abi s .xExtra).toNat + 8 * (j - abi.xRegs) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (a := 8 * (j - abi.xRegs)) (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      refine BeamcProofs.Sim.F0.apart_of_sep ?_ hw (by rw [hx]; omega)
      rw [hx]; rcases hxc f hf with h | h <;> omega

/-- **The register roles at a call** (`ArchCall` plus: `ctx`, the heap register and every CSR are
kept registers; a pushed return address takes at least a word). -/
structure CallRoles (arch : MachEv.Arch) : Prop where
  call : ArchCall arch
  ctx : KeepReg arch arch.ctxReg
  heap : KeepReg arch arch.heapReg
  csrs : ∀ r ∈ arch.csrs, KeepReg arch r
  ra8 : arch.raReg = none → 8 ≤ arch.raPush

/-- **`CALLPOST`: the machine part of the callee invariant at the call edge** — the pushed frame and
`SoFar` with the frame down — from the caller's separation facts, the register roles, the `ctx`
layout (`stack_limit` apart from the `ctx` x registers) and where the caller's roots live (a kept
register or a word of the caller's live stack: `CALLPOST-ROOTS`). -/
theorem callPost {s s₁ : State W} (roles : CallRoles arch) (site : CallSite prog tbl s)
    (e : MachEvStep arch abi prog tbl runtime s [] s₁) (sen : s.entered = true)
    (sep : Separated arch abi s) (xp : XExtraPlaced abi s)
    (hspTop : (s.m.regs arch.spReg).toNat ≤ s.stackTop.toNat)
    (hlimX : ∀ j, j < abi.xRegs → BeamcProofs.Sim.F0.Apart8
      (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .stackLimit))
      (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff (.xReg j))))
    (hroots : ∀ i x, i ≤ s.frames.length → x ∈ rowAt prog s i →
      (∃ r, lvlLoc arch prog s 0 i x = .reg r ∧ KeepReg arch r) ∨
      ∃ a, lvlLoc arch prog s 0 i x = .slot (BitVec.ofNat 64 a) ∧ InStack arch s a) :
    s₁.frames = ⟨s.func, s.m.pc + 1, s.m.regs arch.spReg - BitVec.ofNat 64 arch.raPush⟩ ::
      s.frames ∧ SoFar arch abi prog s s₁ := by
  obtain ⟨hfr, uen⟩ := callEdge_frames roles.call site e
  obtain ⟨hproc, hlo, -, -, hreg⟩ := callEdge_keep site e
  have hlim := callEdge_ctxWord site e sep xp roles.ra8 hspTop .stackLimit trivial hlimX
  refine ⟨hfr, soFar_entry hfr sen uen (hreg _ roles.ctx) hproc
    (callEdge_heapView site e sep xp roles.ra8 hspTop roles.heap)
    (fun a ha _ => callEdge_stackWord site e sep xp roles.ra8 (callEdge_lo site e) a ha)
    (fun i x hi hx => ?_) (fun r hr => hreg r (roles.csrs r hr)) (fun _ => ⟨hlo, ?_, ?_⟩)⟩
  · rcases hroots i x hi hx with ⟨r, hl, hk⟩ | ⟨a, hl, ha⟩
    · rw [hl]; exact hreg r hk
    · rw [hl]; exact callEdge_stackWord site e sep xp roles.ra8 (callEdge_lo site e) a ha
  · rw [hlim]; assumption
  · exact le_of_eq (by rw [hlim])


/-- **x86-64's call roles.** -/
theorem callRoles_x86 : CallRoles Arch.x86 where
  call := ⟨by decide, by decide, by decide⟩
  ctx := by unfold KeepReg; decide
  heap := by unfold KeepReg; decide
  csrs := by unfold KeepReg; decide
  ra8 := fun _ => by decide

/-- **AArch64's call roles** (the return address in `x30`, nothing pushed). -/
theorem callRoles_a64 : CallRoles Arch.a64 where
  call := ⟨by decide, by decide, by decide⟩
  ctx := by unfold KeepReg; decide
  heap := by unfold KeepReg; decide
  csrs := by unfold KeepReg; decide
  ra8 := fun h => by simp [Arch.a64] at h


/-- **The real `ctx` layout keeps `stack_limit` apart from the `ctx` x registers** (`0x10` against
`0x68 + 8 i`, `abi.rs`), at every `ctx` address. -/
theorem limX_abiReal (A : BitVec 64) (j : Nat) (hj : j < BeamcProofs.Sim.F0.AbiWitness.abiReal.xRegs) :
    BeamcProofs.Sim.F0.Apart8
      (A + BitVec.ofNat 64 (BeamcProofs.Sim.F0.AbiWitness.abiReal.ctxOff .stackLimit))
      (A + BitVec.ofNat 64 (BeamcProofs.Sim.F0.AbiWitness.abiReal.ctxOff (.xReg j))) := by
  have e : ∀ x y : BitVec 64, (A + x) - (A + y) = x - y := fun x y => by abel
  unfold BeamcProofs.Sim.F0.Apart8
  rw [e]
  simp only [BeamcProofs.Sim.F0.AbiWitness.abiReal] at hj ⊢
  interval_cases j <;> decide


/-- **`CALLPOST-ROOTS`**: every caller root lives in a kept register (a CSR: the program's register
roots are CSRs, `Top/MachEvInst.lean` `flocOf`) or in a word of the caller's live stack (its own
root slots below `stackTop`, `CurRootsInStack`; the callers' through `frameLoc`, `RootsInStack`). -/
theorem roots_call {s : State W} (roles : CallRoles arch)
    (rs : RootsInStack arch prog s) (crs : CurRootsInStack arch prog s.m.pc s)
    (hcr : ∀ g k r, FLoc.reg r ∈ (prog.stackRoots g k).getD [] → r ∈ arch.csrs) :
    ∀ i x, i ≤ s.frames.length → x ∈ rowAt prog s i →
      (∃ r, lvlLoc arch prog s 0 i x = .reg r ∧ KeepReg arch r) ∨
      ∃ a, lvlLoc arch prog s 0 i x = .slot (BitVec.ofNat 64 a) ∧ InStack arch s a := by
  intro i x hi hx
  cases i with
  | zero =>
    simp only [rowAt] at hx
    simp only [lvlLoc, Nat.add_zero, ↓reduceIte]
    cases x with
    | reg r => exact .inl ⟨r, rfl, roles.csrs r (hcr _ _ r hx)⟩
    | slot off =>
      have hb := crs off hx
      have hsp := (s.m.regs arch.spReg).isLt
      have htop := s.stackTop.isLt
      have hsum : (s.m.regs arch.spReg + BitVec.ofNat 64 off).toNat =
          (s.m.regs arch.spReg).toNat + off := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := off) (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      refine .inr ⟨(s.m.regs arch.spReg + BitVec.ofNat 64 off).toNat, ?_, ?_, ?_⟩
      · show Loc.slot _ = Loc.slot _
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, hsum]; omega
      · rw [hsum]; omega
      · rw [hsum]; exact hb
  | succ k =>
    have hk : k < s.frames.length := by omega
    obtain ⟨fr, hfr⟩ : ∃ fr, s.frames[k]? = some fr := ⟨_, List.getElem?_eq_getElem hk⟩
    simp only [rowAt, hfr, Option.bind_some] at hx
    simp only [lvlLoc, Nat.add_zero, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hfr,
      Option.map_some, Option.getD_some]
    have hmem : (fr, k) ∈ s.frames.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hfr
    cases hl : frameLoc arch prog s k (fr.sp + BitVec.ofNat 64 arch.raPush) x with
    | slot a =>
      obtain ⟨h1, h2⟩ := rs _ hmem x hx a hl
      exact .inr ⟨a.toNat, by simp, h1, h2⟩
    | reg r =>
      refine .inl ⟨r, rfl, roles.csrs r ?_⟩
      cases x with
      | slot off => simp [frameLoc] at hl
      | reg r' =>
        have : r' = r := by
          simp only [frameLoc] at hl
          split at hl <;> simp_all
        subst this
        exact hcr _ _ r' hx


/-- **`ROOTS-IN-STACK-CHAIN`, the push** (K2's shape): a non-tail call that pushes the caller's frame
keeps the callers' roots in the live stack. The new frame's roots are the caller's own slots
(`CurRootsInStack` at the call) and CSRs in their registers (the callee's frame is not up yet); an
older frame's roots resolve where they did (the younger frames seen from it are the caller's). -/
theorem RootsInStack.push {s s' : State W}
    (h : RootsInStack arch prog s) (cur : CurRootsInStack arch prog s.m.pc s)
    (fr : s'.frames = ⟨s.func, s.m.pc + 1, s'.m.regs arch.spReg⟩ :: s.frames)
    (sp : (s'.m.regs arch.spReg).toNat + arch.raPush = (s.m.regs arch.spReg).toNat)
    (top : s'.stackTop = s.stackTop)
    (sen : s.entered = true) (uen : s'.entered = false) :
    RootsInStack arch prog s' := by
  have hsp := (s.m.regs arch.spReg).isLt
  have hbase : s'.m.regs arch.spReg + BitVec.ofNat 64 arch.raPush = s.m.regs arch.spReg := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := arch.raPush) (by omega), sp]
    exact Nat.mod_eq_of_lt hsp
  intro p hp x hx a ha
  rw [fr] at hp
  obtain ⟨⟨f, k⟩, rfl⟩ : ∃ q : MachFrame × Nat, p = q := ⟨p, rfl⟩
  have hk := List.mk_mem_zipIdx_iff_getElem?.mp hp
  rw [top]
  cases k with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    simp only at hx ha
    rw [hbase] at ha
    cases x with
    | reg r =>
      simp [frameLoc, youngerFrames, uen] at ha
    | slot off =>
      simp only [frameLoc, Loc.slot.injEq] at ha
      subst ha
      have hb := cur off hx
      have htop := s.stackTop.isLt
      have hsum : (s.m.regs arch.spReg + BitVec.ofNat 64 off).toNat =
          (s.m.regs arch.spReg).toNat + off := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := off) (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hsum]; omega
  | succ k =>
    simp only [List.getElem?_cons_succ] at hk
    have hmem : (f, k) ∈ s.frames.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hk
    have hy : youngerFrames arch s' (k + 1) = youngerFrames arch s k := by
      simp [youngerFrames, fr, uen, sen, List.take_succ_cons, List.reverse_cons, hbase]
    have ha' : frameLoc arch prog s k (f.sp + BitVec.ofNat 64 arch.raPush) x = .slot a := by
      cases x with
      | slot off => simpa [frameLoc] using ha
      | reg r => simpa [frameLoc, hy] using ha
    obtain ⟨h1, h2⟩ := h _ hmem x hx a ha'
    exact ⟨by omega, h2⟩

end BeamcProofs.RouteB.Checker.CalleeCallPost

import BeamcProofs.Top.R10.SaveSlotCollect

/-!
# Why `ProgOfImage` asks for a safepoint wherever there are roots (x86-64)

`ThunkReturnAllX86` asks `ThunkReturnX86` for every program `ProgOfImage` allows. The clauses that tie a function's
roots, frame size and saved registers to the object's stack map speak only of calls with a safepoint. `progB` is
`progS` with the calls of `g/2` cut down to one collector call without a safepoint, and with no saved register. It
meets every clause but `safepoint` (`clauses_B`), but its roots miss the save slot, so the runtime of
`Top/R10/SaveSlotCollect.lean`, which moves the term in the slot, fails `ThunkReturnX86` at `progB`
(`not_thunkReturn_B`). `ProgOfImage.safepoint` rules `progB` out (`not_progOfImage_B`), and with it that runtime meets
the clause for every program (`saveSlot_moves`).
-/

namespace BeamcProofs.Top.R10.SaveSlotAll

open Aeneas Aeneas.Std Result
open beamc_core
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.X86YieldWitness (CTX SP)
open BeamcProofs.Top.OpFactsX86Cert (x86CalleeSym)
open BeamcProofs.Top.LoadsImageWitness (bootRetBV noLiterals runtimeF0)
open BeamcProofs.Top.R10.SaveSlotObject
open BeamcProofs.Top.R10.SaveSlotCollect

set_option maxRecDepth 100000

variable {dataAddr : String → Option (BitVec 64)}

/-- `g/2`'s ops in `progB`: the collector's call at op 44 without a safepoint, and no other call. -/
def opsB : List mach.MachOp := List.replicate 44 .Ret ++ [.CallRt .GcAlloc 4294967295#u32]

/-- `progS` with `g/2` replaced: its only call has no safepoint, and it says it saves no register. -/
noncomputable def progB : Prog :=
  { progS with
    funcs := progS.funcs.set 1 opsB
    savedCsrMask := fun g => if g = 1 then 0 else progS.savedCsrMask g }

theorem opB_ne {g : Nat} (hg : g ≠ 1) (k : Nat) : progB.opAt g k = progS.opAt g k := by
  show ((progS.funcs.set 1 opsB)[g]?).bind (·[k]?) = _
  rw [List.getElem?_set_ne (Ne.symm hg)]
  rfl

theorem funcB : progB.funcs[1]? = some opsB := by
  show (progS.funcs.set 1 opsB)[1]? = _
  rw [List.getElem?_set_self (by decide +kernel)]

theorem opB_one (k : Nat) : progB.opAt 1 k = opsB[k]? := by
  show (progB.funcs[1]?).bind (·[k]?) = _
  rw [funcB]
  rfl

theorem opsB_cases {k : Nat} {op : mach.MachOp} (h : opsB[k]? = some op) :
    op = .Ret ∨ op = .CallRt .GcAlloc 4294967295#u32 := by
  rcases List.mem_append.mp (List.mem_of_getElem? h) with h | h
  · exact .inl (List.eq_of_mem_replicate h)
  · exact .inr (List.mem_singleton.mp h)

/-- The calls with a safepoint are those of `progS` outside `g/2`. -/
theorem spB {g k : Nat} (h : SafepointCallAt progB g k) : g ≠ 1 ∧ SafepointCallAt progS g k := by
  have hg : g ≠ 1 := by
    rintro rfl
    rcases h with ⟨f, n, h, hn⟩ | ⟨r, n, h, hn⟩ | ⟨s, n, h, hn⟩ <;> rw [opB_one] at h <;>
      rcases opsB_cases h with e | e <;> cases e
    exact hn rfl
  refine ⟨hg, ?_⟩
  unfold SafepointCallAt at h ⊢
  simpa only [opB_ne hg] using h

theorem savedB {g : Nat} (hg : g ≠ 1) : progB.saved Arch.x86 g = progS.saved Arch.x86 g := by
  show savedCsrs _ (if g = 1 then 0 else progS.savedCsrMask g) = _
  rw [ite_eq_right hg]
  rfl

/-- **`progB` meets every field of `ProgOfImage` but `safepoint`**: those on the stack map speak only of calls with a
safepoint, and the others read what `progB` has from `progS`. In the order of the fields. -/
theorem clauses_B :
    -- `table`, `stackRoots`, `frameSize`, `csrMask`, `walked`
    (tblS Unit = abiTable Arch.x86 reservedThunk unpackMfa
        (fun m f a => (objS.entries m f a).map (BitVec.ofNat 64)) ∧
      (∀ g k e, SafepointCallAt progB g k → objS.stackMap (progB.retAddr g (k + 1)).toNat = some e →
        ∃ l, progB.stackRoots g (k + 1) = some l ∧ l.Perm (stackMapRoots Arch.x86 e)) ∧
      (∀ g k e, SafepointCallAt progB g k → objS.stackMap (progB.retAddr g (k + 1)).toNat = some e →
        e.frame_size.val = progB.frameSize g) ∧
      (∀ g k e, SafepointCallAt progB g k → objS.stackMap (progB.retAddr g (k + 1)).toNat = some e →
        savedCsrs Arch.x86.csrs (rowCsrMask e) = progB.saved Arch.x86 g ∧
          (progB.saved Arch.x86 g ≠ [] → 8 * ((progB.saved Arch.x86 g).length +
            (if Arch.x86.lr.isSome then 1 else 0)) ≤ progB.frameSize g)) ∧
      ∀ g k, SafepointCallAt progB g k → (tblS Unit).calleeAt progB g k ≠ some (.rt .BifCmp) →
        objS.stackMap (progB.retAddr g (k + 1)).toNat ≠ none) ∧
    -- `atomName`, `atomCount`, `bifFirst`, `literals`, `entryRet`
    ((∀ n, progB.atomName n = objS.atoms.getD n "") ∧ progB.atomCount ≤ objS.atoms.length ∧
      progB.bifFirst = BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.BifFirstN objS.atoms ∧
      progB.literals = noLiterals ∧ progB.entryRet = bootRetBV) ∧
    -- `funcCount`, `funcAt`, `modAtom`, `funIndexAt`, `bifOfKey`, `xret`
    (progB.funcs.length = objS.funcs.length ∧
      (∀ g e, (objS.funcs[g]?).map (·.1) = some e → progB.funcAt (BitVec.ofNat 64 e) = some g) ∧
      (∀ g, progB.modAtom g = ((objS.funcs[g]?).map (·.2.1)).getD 0) ∧
      (∀ g, progB.funIndexAt g = objS.funIndexOf g) ∧ progB.bifOfKey = directBifKey objS ∧
      objS.xret.map (BitVec.ofNat 64) = some progB.xret) := by
  have hp := progOfImage_saveSlot Unit
  refine ⟨⟨hp.table, fun g k e hsp he => hp.stackRoots g k e (spB hsp).2 he,
    fun g k e hsp he => hp.frameSize g k e (spB hsp).2 he, fun g k e hsp he => ?_,
    fun g k hsp hne => hp.walked g k (spB hsp).2 fun h => hne ?_⟩,
    ⟨hp.atomName, hp.atomCount, hp.bifFirst, hp.literals, hp.entryRet⟩,
    ?_, hp.funcAt, hp.modAtom, hp.funIndexAt, hp.bifOfKey, hp.xret⟩
  · rw [savedB (spB hsp).1]
    exact hp.csrMask g k e (spB hsp).2 he
  · rw [← h]
    unfold AbiTable.calleeAt
    rw [opB_ne (spB hsp).1]
  · show (progS.funcs.set 1 opsB).length = _
    rw [List.length_set]
    exact hp.funcCount

/-- **`ProgOfImage` rules `progB` out**: `g/2`'s collector call has roots and no safepoint. -/
theorem not_progOfImage_B (tbl : AbiTable Unit) : ¬ ProgOfImage Arch.x86 objS noLiterals bootRetBV progB tbl :=
  fun hp =>
  (spB (safeAt hp (g := 1) (k := 44) (by
    show (progS.stackRoots 1 45).isSome = true
    rw [roots_45]; rfl))).1 rfl

/-! ## The state, with `progB` -/

theorem op_44B : progB.opAt 1 44 = some (.CallRt .GcAlloc 4294967295#u32) := by
  rw [opB_one]
  rfl

theorem callee_44B : (tblS Unit).calleeAt progB 1 44 = some (.rt .GcAlloc) := by
  unfold AbiTable.calleeAt
  rw [op_44B]

theorem csok_B : CallSiteOk Arch.x86 abiReal progB ((tblS Unit).row (.rt .GcAlloc)) (.rt .GcAlloc) msS := csok_S

/-- With no saved register in `g/2`, `f/2`'s `rbx` is looked for in `rbx`. -/
theorem loc_B (base : BitVec 64) : frameLoc Arch.x86 progB msS 0 base (.reg 3) = .reg 3 := by
  have young : youngerFrames Arch.x86 msS 0 = [(1, SP)] := rfl
  have none_ : saveSlot Arch.x86 progB 1 SP 3 = none := by
    have saved : progB.saved Arch.x86 1 = [] := by decide +kernel
    unfold saveSlot
    rw [saved]
    rfl
  unfold frameLoc
  dsimp only
  rw [young, List.findSome?_cons, none_]
  rfl

theorem guard_B : Guard Arch.x86 abiReal progB (tblS Unit) msS := by
  refine ⟨fun c hc => ?_, fun ops hops => ?_, fun _ _ h => (by cases h), fun _ h => ?_,
    noIndirect_of_op (s := msS) (op := .CallRt .GcAlloc 4294967295#u32) op_44B
      (fun _ _ h => by cases h) (fun _ h => by cases h)⟩
  · obtain rfl := Option.some.inj (callee_44B.symm.trans hc)
    exact csok_B
  · obtain rfl : opsB = ops := Option.some.inj (funcB.symm.trans hops)
    have hn : nextNonLabel opsB msS.m.pc = 44 := by
      show nextNonLabel opsB 44 = 44
      have hk : opsB[44]? = some (.CallRt .GcAlloc 4294967295#u32) := rfl
      obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp hk
      unfold nextNonLabel
      rw [dite_eq_left hlt]
      simp only [e]
    rw [hn]
    exact ⟨fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
  · rw [show (tblS Unit).calleeAt progB msS.func msS.m.pc = _ from callee_44B] at h
    cases h

theorem rootsIn_B : RootsInStack Arch.x86 progB msS := by
  intro p hp x hx a ha
  obtain rfl := List.mem_singleton.mp hp
  change x ∈ (progS.stackRoots 0 16).getD [] at hx
  rw [roots_16] at hx
  obtain rfl := List.mem_singleton.mp hx
  rw [loc_B] at ha
  cases ha

theorem enter_B : X86RtEnter progB (x86Scratch (.rt .GcAlloc)) msS tS := by
  refine ⟨enter_S.1, enter_S.2.1, enter_S.2.2.1, fun fr h => ?_⟩
  rw [show progB.opAt msS.func msS.m.pc = _ from op_44B] at h
  cases h

/-- The save slot is not a root for `progB`. -/
theorem slot_not_root (w : CtxField → Bool) :
    MachEv.Loc.slot (SP + 16) ∉ machRoots Arch.x86 abiReal progB msS 45 0 w := by
  intro h
  unfold machRoots at h
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap] at h
  rcases h with ((⟨x, hx, e⟩ | ⟨⟨fr, j⟩, hfr, x, hx, e⟩) | ⟨f, ⟨hf, -⟩, e⟩) | ⟨i, ⟨hi, -⟩, -⟩
  · change x ∈ (progS.stackRoots 1 45).getD [] at hx
    rw [roots_45] at hx
    simp only [Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · cases e
    · have e' : SP + BitVec.ofNat 64 0 = SP + 16 := MachEv.Loc.slot.inj e
      exact absurd e' (by decide)
  · have hp := List.mem_singleton.mp hfr
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    change x ∈ (progS.stackRoots 0 16).getD [] at hx
    rw [roots_16] at hx
    obtain rfl := List.mem_singleton.mp hx
    rw [loc_B] at e
    cases e
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact absurd (show CTX + BitVec.ofNat 64 (abiReal.ctxOff .excReason) = SP + 16 from MachEv.Loc.slot.inj e)
        (by decide)
    · exact absurd (show CTX + BitVec.ofNat 64 (abiReal.ctxOff .excTrace) = SP + 16 from MachEv.Loc.slot.inj e)
        (by decide)
  · exact absurd (List.mem_range.mp hi) (by simp)

/-- **The runtime that moves the save slot's root fails `ThunkReturnX86` at `progB`**: `progB`'s roots do not have the
slot, so its row keeps the word there. -/
theorem not_thunkReturn_B :
    ¬ ThunkReturnX86 objS.text objS.relocs dataAddr abiCollect runtimeF0 (x86RedsBackend objS.text) objS.redsSites abiReal
        progB (tblS Unit) x86CalleeSym x86Scratch (objRows Arch.x86 objS) := by
  intro H
  have hrel : RelocAtX86 objS.relocs 308 (x86CalleeSym (.rt .GcAlloc)) := by
    rw [gc_callee_sym]; exact reloc_308
  obtain ⟨tr, s', row, -, -, -, -, regs⟩ :=
    (H (.rt .GcAlloc) 308 hrel tS msS rfl rfl callee_44B csok_B trivial sep_S rfl limit_S
      (by decide) (by decide) guard_B inMem_S rfl rfl (by decide) (fun _ => ⟨chain_S, rootsIn_B, curIn_S⟩) enter_B).1
      _ _ edge_S
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, stack, -⟩ := row
  have before : msS.m.mem.read64 (SP + 16) = Xold := by decide +kernel
  have after : s'.m.mem.read64 (SP + 16) = Xnew := by
    rw [← regs.mem, collect_mem]
    decide +kernel
  rcases stack rfl 0x8010 ⟨by decide, by decide⟩ rfl with ⟨_, _, h, -⟩ | h | ⟨-, h⟩
  · cases h
  · have h' : s'.m.mem.read64 (SP + 16) = msS.m.mem.read64 (SP + 16) := h
    rw [before, after] at h'
    exact absurd h' (by decide)
  · exact slot_not_root _ h

end BeamcProofs.Top.R10.SaveSlotAll

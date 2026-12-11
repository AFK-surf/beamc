/-
# F0-BOOT, the native side on x86-64 (`BootNative`, headline field 28's input)

`f0_bootNative` proves `BootEntry.BootNative er outer` (`Top/F0/BootEntry.lean`) for the F0 run,
from:

* the boot premise of the top theorems with G1 (`BootsAtExports … (BootEnteredX86 abiReal literals)`,
  `ExportBoot.entered_isa`, META-LOAD), `literals = (progS er).literals` and
  `er = bootRet` (the boot frame's return word, `entered_ret`);
* the loaded export table at the three exports is the x-entry address `addr g` (`entries`; from
  `DriverAgrees obj img` and the run's image `Image.ofCompiled tablesF0`, the x-entries 310 / 315 /
  320 = B4's `xentryAddrF0`, by evaluation once #1158 is in);
* the x-entry stub (`XEntryF0`: what it does to the state, `encode_xentry`): B4's `xentryPostF0` /
  `xentryAddrF0` (`Top/F0/FirstHopX86.lean`) satisfy it;
* **`relatedBoot`** (open, owner K2): the first hop relates a native state at the x-entry of `g`
  to a `MachEv` boot state of `g` that the state after the stub matches (`IsaMachEvRelX86`): B4's
  `firstHopObjF0_related_boot`, with `outer := firstHopObjF0 …`.

The `MachEv` boot state is `BootEntered.bootState` of the state after the stub, related by
`isaMachEvRel_boot_x86` (`Sim/MachToIsa/BootRel.lean`); the argument of `module_info/1` is G1's
`x_regs[0]`, which the stub loads into `rdi`; `world` and `mailbox` are G1's.
-/
import BeamcProofs.Top.F0.BootEntry
import BeamcProofs.Sim.MachToIsa.BootRel

namespace BeamcProofs.Top.F0.BootNativeX86

open Aeneas Aeneas.Std
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (heapView ArgsRepr Init Arch Abi Prog)
open BeamcProofs.Sim.BootEntered
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.WitnessStF0 (pS certS fcA fcB fcC fnA fnB fnC functions_eq abiS progS
  thunkOfS unpackS exportOfS)
open BeamcProofs.Top.F0.BootEntry
open BeamcProofs.Top.F0.LinksWitness (f0Lowered f0_lowLinks)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programLink)

/-! ## Which function a call starts -/

/-- The certified functions of the F0 run: `f/0` at base 0, `module_info/0` at 4, `module_info/1`
at 8. -/
theorem certS_cases {g : Nat} {fc : MachRel.FuncCert} (h : certS.funcs g = some fc) :
    (g = 0 ∧ fc = { fcA with fn := fnA }) ∨ (g = 1 ∧ fc = { fcB with fn := fnB }) ∨
      (g = 2 ∧ fc = { fcC with fn := fnC }) := by
  match g, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj (certS_0.symm.trans h)).symm⟩
  | 1, h => exact .inr (.inl ⟨rfl, (Option.some.inj (certS_1.symm.trans h)).symm⟩)
  | 2, h => exact .inr (.inr ⟨rfl, (Option.some.inj (certS_2.symm.trans h)).symm⟩)
  | n + 3, h =>
    simp [certS, functions_eq] at h

/-- A call with a lowered entry is a call of one of the three exports, at its base. -/
theorem f0_entry_mfa {call : ExportedCall} {point : Point}
    (entered : call.entry f0Lowered = some point) :
    (call.modAtom = 31 ∧ call.funAtom = 32 ∧ call.args.length = 0 ∧ point = ⟨31, 0⟩) ∨
      (call.modAtom = 31 ∧ call.funAtom = 33 ∧ call.args.length = 0 ∧ point = ⟨31, 4⟩) ∨
      (call.modAtom = 31 ∧ call.funAtom = 33 ∧ call.args.length = 1 ∧ point = ⟨31, 8⟩) := by
  unfold ExportedCall.entry at entered
  split at entered
  · split at entered
    · rename_i pc exported
      cases entered
      cases found : (programLink pS).exportId call.modAtom call.funAtom call.args.length with
      | none =>
        rw [programExt_exports_none f0_lowLinks found] at exported
        simp only [linkExternal] at exported
        split at exported <;> cases exported
      | some id =>
        rcases f0_exportId_cases found with ⟨hm, hn, ha⟩ | ⟨hm, hn, ha⟩ | ⟨hm, hn, ha⟩
        · rw [hm, hn, ha] at exported
          have := pc_of_isFunctionAt exported f0_exports_mi1
          subst this
          exact .inr (.inr ⟨hm, hn, ha, by rw [hm]⟩)
        · rw [hm, hn, ha] at exported
          have := pc_of_isFunctionAt exported f0_exports_mi0
          subst this
          exact .inr (.inl ⟨hm, hn, ha, by rw [hm]⟩)
        · rw [hm, hn, ha] at exported
          have := pc_of_isFunctionAt exported f0_exports_f0
          subst this
          exact .inl ⟨hm, hn, ha, by rw [hm]⟩
    · cases entered
  · cases entered

/-! ## The x-entry stub -/

/-- What the theorem uses of the x-entry stub (`encode_xentry`, `encode/x86_64.rs:1474-1507`) of the
three functions: it ends at op 0, keeps the memory and every register but `rdi`, and for
`module_info/1` loads `x_regs[0]` (`[r15 + 0x68]`) into `rdi`. B4's `xentryPostF0` / `xentryAddrF0` satisfy it. -/
structure XEntryF0 (er : BitVec 64) (post : Nat → X86St → X86St) (addr : Nat → Nat) : Prop where
  pc : ∀ g x, g < 3 → (post g x).pc = opAddrOf (progS er) g 0
  mem : ∀ g x, (post g x).mem = x.mem
  keep : ∀ g x r, r ≠ 7 → (post g x).r r = x.r r
  rdi : ∀ x, (post 2 x).r 7 = x.mem.read64 (x.r 15 + 104)

/-! ## The native side of F0-BOOT -/

variable {World : Type} {obj : Image}
  {model : NativeModel (x86LTSR obj.text obj.relocs).St World}

/-- The heap view of the boot state is G1's. -/
theorem heap_boot {er : BitVec 64} {literals : Mem} (hlit : literals = (progS er).literals)
    {post : Nat → X86St → X86St} {addr : Nat → Nat} (xe : XEntryF0 er post addr) (g : Nat)
    (x : X86St) (proc : MachEv.Proc World) (lo top : BitVec 64) :
    heapView Arch.x86 (progS er)
        (bootState (progS er) g (post g x).r (post g x).mem proc lo top) =
      bootHeap Arch.x86 literals (bootView (x.r Arch.x86.heapReg) x.mem proc lo top) := by
  subst hlit
  have h13 : (post g x).r Arch.x86.heapReg = x.r Arch.x86.heapReg := xe.keep g x 13 (by decide)
  simp only [heapView, bootHeap, bootView, bootState, xe.mem, h13]
  rfl

/-- The head of a list related index-wise to `range`. -/
theorem forall₂_range_zero {R : Nat → FullVal → Prop} {l : List FullVal} {v : FullVal}
    (h : List.Forall₂ R (List.range l.length) l) (hv : l[0]? = some v) : R 0 v := by
  cases l with
  | nil => cases hv
  | cons w l =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
    subst hv
    rw [List.length_cons, List.range_succ_eq_map] at h
    cases h with
    | cons r _ => exact r

/-- The common part: from G1 at the x-entry of `g` (`core`), the boot state of `g` after the stub
is related, with `Init`, `world` and `mailbox`; the argument clause is passed in (`args`). -/
theorem native_of {er : BitVec 64} {literals : Mem} (hlit : literals = (progS er).literals)
    {post : Nat → X86St → X86St} {addr : Nat → Nat} (xe : XEntryF0 er post addr)
    {outer : FirstHop (x86LTSR obj.text obj.relocs) (x86RedsBackend obj.text) model
      obj abiS (progS er) thunkOfS unpackS exportOfS}
    (relatedBoot : ∀ (g : Nat) (s0 : MachEv.State World) native, g < 3 →
      Init Arch.x86 abiS (progS er) g s0 → native.cpu.pc = addr g →
      IsaMachEvRelX86 abiS (progS er) s0 (post g native.cpu) → outer.related native s0 [])
    {g : Nat} (hg : g < 3) {native : EventState X86St World} (pcAddr : native.cpu.pc = addr g)
    (retAt : x86BootRet native.cpu = er) {args : List FullVal} {process : Process World}
    {proc : MachEv.Proc World} {lo top : BitVec 64}
    (core : BootEnteredCore Arch.x86 abiReal literals (native.cpu.r Arch.x86.ctxReg)
      (native.cpu.r Arch.x86.heapReg) (native.cpu.r Arch.x86.spReg) native.cpu.mem args process
      proc lo top)
    (P : MachEv.State World → Prop)
    (argsOk : P (bootState (progS er) g (post g native.cpu).r (post g native.cpu).mem proc lo top)) :
    ∃ s0, outer.related native s0 [] ∧ Init Arch.x86 abiS (progS er) g s0 ∧ P s0 ∧
      s0.proc.world = process.world ∧
      ArgsRepr (heapView Arch.x86 (progS er) s0) s0.proc.mailbox
        (process.mailbox.messages.map (·.value)) := by
  have k4 : (post g native.cpu).r 4 = native.cpu.r 4 := xe.keep g _ 4 (by decide)
  have k13 : (post g native.cpu).r 13 = native.cpu.r 13 := xe.keep g _ 13 (by decide)
  have k15 : (post g native.cpu).r 15 = native.cpu.r 15 := xe.keep g _ 15 (by decide)
  have core' : BootEnteredCore Arch.x86 abiReal literals ((post g native.cpu).r Arch.x86.ctxReg)
      ((post g native.cpu).r Arch.x86.heapReg) ((post g native.cpu).r Arch.x86.spReg)
      (post g native.cpu).mem args process proc lo top := by
    simp only [Arch.x86] at core ⊢
    rw [k4, k13, k15, xe.mem]
    exact core
  have ret : (post g native.cpu).mem.read64 ((post g native.cpu).r 4) = (progS er).entryRet := by
    rw [k4, xe.mem]; exact retAt
  obtain ⟨init, rel⟩ := isaMachEvRel_boot_x86 ret (xe.pc g _ hg) core'
  refine ⟨_, relatedBoot g _ native hg init pcAddr rel, init, argsOk, core.world, ?_⟩
  rw [heap_boot hlit xe g native.cpu proc lo top]
  exact core.mailbox

/-- **F0-BOOT, the native side, on x86-64**: `BootNative er outer` for the F0 run (see the file
header for the hypotheses; `relatedBoot` is B4's first-hop boot lemma). -/
theorem f0_bootNative {er bootRet : BitVec 64} {literals : Mem}
    {funs : FunSignatures} {textLength : Nat}
    (booting : model.BootsAtExports (x86RedsBackend obj.text).pc x86BootRet funs bootRet
      (fun _ args process s => BootEnteredX86 abiReal literals args process s) textLength)
    (hlit : literals = (progS er).literals) (her : er = bootRet)
    {post : Nat → X86St → X86St} {addr : Nat → Nat} (xe : XEntryF0 er post addr)
    (entries : obj.entries 31 32 0 = some (addr 0) ∧ obj.entries 31 33 0 = some (addr 1) ∧
      obj.entries 31 33 1 = some (addr 2))
    {outer : FirstHop (x86LTSR obj.text obj.relocs) (x86RedsBackend obj.text) model
      obj abiS (progS er) thunkOfS unpackS exportOfS}
    (relatedBoot : ∀ (g : Nat) (s0 : MachEv.State World) native, g < 3 →
      Init Arch.x86 abiS (progS er) g s0 → native.cpu.pc = addr g →
      IsaMachEvRelX86 abiS (progS er) s0 (post g native.cpu) → outer.related native s0 []) :
    BootNative er outer := by
  intro call process native booted g fc hfc entered
  obtain ⟨entry, found, ⟨proc, lo, top, core⟩⟩ := booting.boot_isa booted
  have atEntry : native.cpu.pc = entry := by
    obtain ⟨⟨b, eq⟩, _⟩ := booting
    rw [eq] at booted
    obtain ⟨entry', found', pcAt⟩ := ExportBoot.boot_entry booted
    rw [found] at found'
    cases found'
    exact pcAt
  have retAt : x86BootRet native.cpu = er := her ▸ booting.boot_ret booted
  obtain ⟨e310, e315, e320⟩ := entries
  have noArgs : ∀ (fc' : MachRel.FuncCert), fc'.entry = [] → ∀ (s0 : MachEv.State World),
      ∀ (j : Nat) id r v, fc'.entry[j]? = some id → Arch.x86.cArgs[j]? = some r →
        call.args[j]? = some v →
        ∃ ty, SsaSym.TyIs fc'.fn id ty ∧ LaneRepr (heapView Arch.x86 (progS er) s0) ty (s0.m.regs r) v :=
    fun fc' h _ j id _ _ hid => by rw [h] at hid; simp at hid
  rcases certS_cases hfc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases f0_entry_mfa entered with ⟨hm, hn, ha, hp⟩ | ⟨hm, hn, ha, hp⟩ | ⟨hm, hn, ha, hp⟩ <;>
    simp only [Point.mk.injEq, fcA, fcB, fcC] at hp <;> (try omega)
  · rw [hm, hn, ha, e310] at found
    cases found
    exact native_of hlit xe relatedBoot (by decide) atEntry retAt core _
      (noArgs _ rfl _)
  · rw [hm, hn, ha, e315] at found
    cases found
    exact native_of hlit xe relatedBoot (by decide) atEntry retAt core _
      (noArgs _ rfl _)
  · rw [hm, hn, ha, e320] at found
    cases found
    refine native_of hlit xe relatedBoot (by decide) atEntry retAt core _ ?_
    intro j id r v hid hr hv
    match j, hid, hr with
    | 0, hid, hr =>
      simp only [fcC, List.getElem?_cons_zero, Option.some.injEq] at hid
      simp only [Arch.x86, List.getElem?_cons_zero, Option.some.injEq] at hr
      subst hid hr
      refine ⟨.Term, fnC_param, ?_⟩
      have repr := forall₂_range_zero core.args hv
      rw [heap_boot hlit xe 2 native.cpu proc lo top]
      have r7 : X86St.r (post 2 native.cpu) 7 =
          Memory.read64 (X86St.mem native.cpu) (X86St.r native.cpu 15 + 104) := xe.rdi _
      have hx : xWord abiReal (bootView (X86St.r native.cpu Arch.x86.heapReg) (X86St.mem native.cpu)
            proc lo top) 0 = Memory.read64 (X86St.mem native.cpu) (X86St.r native.cpu 15 + 104) := by
        have c := core.ctx
        simp only [Arch.x86] at c
        simp only [xWord, MachEv.ctxWord, bootView, abiReal, c]
        rfl
      show FullRepr _ (X86St.r (post 2 native.cpu) 7) v
      rw [r7, ← hx]
      exact repr
    | j + 1, hid, _ => simp [fcC] at hid

end BeamcProofs.Top.F0.BootNativeX86

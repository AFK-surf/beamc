/-
# F0 templates: the stack check of `entry` and `cold_grow`

From a function's entry state (`MachEv.EntryInit`: boot, or after a tail call) to `PreFrame` (`Sim/F0/Entry.lean`):

* `preFrame_leaf`: the check is elided (a leaf whose frame is within the guard, `LeafFrame`);
* `entry_probe`: `Lea S0,[SP-n]; Load S1,[CTX+STACK_LIMIT]; CmpRR S0,S1; Jcc Ult -> cold_grow;
  Label back`. Not taken: the frame fits above `stack_limit`, hence above `stackLo`. Taken: the
  run reaches `GrowStack g` with `CallSiteOk`; for every step the grow row allows, `Jmp back`
  and the label lead to `PreFrame` (the new limit is at least `g ≥ FRAME` below the old one, which
  is below SP). When the reservation is exhausted, `MachEv.StackExit` holds at the `GrowStack`
  instead (the allowed middle terminal; nothing to prove here).
-/
import BeamcProofs.Sim.F0.Shared
import BeamcProofs.Sim.F0.Guard
import BeamcProofs.Sim.F0.Rows

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open MachEv MachRel

variable {W : Type}
variable {runtime : Runtime W}

variable {arch : Arch} {abi : Abi} {prog : Prog}

/-- The boot state, as far as `PreFrame` goes, but for the frame bound. -/
theorem preFrame_of_init {s0 : MachEv.State W} {f : Nat} (init : EntryInit arch abi prog f s0)
    (xp : XExtraPlaced abi s0)
    (fit : s0.stackLo.toNat + prog.frameSize s0.func + arch.raPush ≤ (s0.m.regs arch.spReg).toNat) :
    PreFrame arch abi prog runtime s0 s0 := by
  obtain ⟨hf, -, frames, running, entered, ra, env, ctx, pending, big, lo, hi, aligned, limLo,
    limHi, sep⟩ := init
  exact
    { func := rfl, frames := frames, running := running, notEntered := entered,
      stackTop := rfl, stackLo := rfl,
      env := (by rw [hf]; exact env), sp := rfl, ctx := ctx, args := fun _ _ => rfl, xwords := fun _ _ => rfl, ra := ra,
      repr := fun _ _ h => h,
      arrived := ⟨[], .done _, List.take_length, by rw [List.drop_length]; exact .nil⟩, pid := rfl,
      pending := pending, sep := sep,
      xplace := xp, aligned := aligned, lo := lo, hi := hi,
      limitLo := limLo, limitHi := limHi, bigLo := big, fits := fit }

/-- **Leaf entry**: the stack check is elided because the frame is within the guard. -/
theorem preFrame_leaf {s0 : MachEv.State W} {f : Nat} (init : EntryInit arch abi prog f s0)
    (xp : XExtraPlaced abi s0)
    (leaf : prog.frameSize s0.func ≤ abi.stackGuard) (ra16 : arch.raPush ≤ 16) :
    PreFrame arch abi prog runtime s0 s0 := by
  have init' := init
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, limLo, limHi, -⟩ := init'
  exact preFrame_of_init init xp (by omega)

/-- **The certificate of the stack check** of function `g`: the probe at ops 0–4, the cold
fragment at `kc` (`Label`, `GrowStack g'` with `g' ≥ FRAME`, `Jmp back`).

A hand-written Lean mirror of the linear checker's entries `Form::Entry` (`table.rs:260`, the stack
check) and `Form::ColdGrow` (`table.rs:344`) (`crates/beamc-core/src/mach_verify/linear/`). That the
extracted `linear_check` accepting implies it is the open scoreboard row `VERIFY-LINEAR-ROWS`. -/
structure ProbeOk (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (g : Nat)
    (ops : List mach.MachOp) : Prop where
  shape : ∃ (s0r s1r spR ctxR : Std.U8) (n off : Std.I32) (nn : Nat) (cold back gl : Std.U32)
      (kc : Nat) (gs : Std.U32),
    spR.val = arch.spReg ∧ ctxR.val = arch.ctxReg ∧ IsGpr spR ∧ IsGpr ctxR ∧
    ops[0]? = some (.Lea s0r spR n) ∧
    ops[1]? = some (.Load s1r ctxR off) ∧
    ops[2]? = some (.CmpRR s0r s1r) ∧ ops[3]? = some (.Jcc .Ult cold) ∧
    ops[4]? = some (.Label back) ∧ LabelAt ops cold kc ∧
    ops[kc + 1]? = some (.GrowStack gs) ∧ ops[kc + 2]? = some (.Jmp gl) ∧ LabelAt ops gl 4 ∧
    n.bv.signExtend 64 = -(BitVec.ofNat 64 nn) ∧ prog.frameSize g ≤ nn ∧ nn < 2 ^ 31 ∧
    off.bv.signExtend 64 = BitVec.ofNat 64 (abi.ctxOff .stackLimit) ∧
    prog.frameSize g ≤ gs.val ∧
    IsGpr s0r ∧ IsGpr s1r ∧ s0r.val ∉ pinned arch ∧ s1r.val ∉ pinned arch ∧
    s0r.val ∉ arch.cArgs ∧ s1r.val ∉ arch.cArgs ∧ s0r.val ≠ s1r.val

/-- `PreFrame` after local ops that change two scratch registers, the flags and the op only. -/
theorem preCheck_scratch {s0 : MachEv.State W} {u : MachEv.State W}
    (pre : PreCheck arch abi prog runtime s0 u) {m' : MState} (x y : Nat)
    (hx : x ∉ pinned arch) (hy : y ∉ pinned arch) (hxa : x ∉ arch.cArgs) (hya : y ∉ arch.cArgs)
    (regs' : ∀ r, r ≠ x → r ≠ y → m'.regs r = u.m.regs r) (mem' : m'.mem = u.m.mem)
    (env' : m'.env = u.m.env) :
    PreCheck arch abi prog runtime s0 { u with m := m' } := by
  have keep : ∀ r ∈ pinned arch, m'.regs r = u.m.regs r :=
    fun r hr => regs' r (fun e => hx (e ▸ hr)) (fun e => hy (e ▸ hr))
  have spP : arch.spReg ∈ pinned arch := by simp [pinned]
  have ctxP : arch.ctxReg ∈ pinned arch := by simp [pinned]
  have heapP : arch.heapReg ∈ pinned arch := by simp [pinned]
  have spE : m'.regs arch.spReg = u.m.regs arch.spReg := keep _ spP
  have viewE : heapView arch prog { u with m := m' } = heapView arch prog u :=
    heapView_eq rfl (keep _ heapP) mem'
  have ctxE : ∀ f, ctxWord abi { u with m := m' } f = ctxWord abi u f := by
    intro f; show m'.mem.read64 _ = _; rw [mem']; rfl
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := pre.sep
  exact
    { func := pre.func, frames := pre.frames, running := pre.running,
      notEntered := pre.notEntered, stackTop := pre.stackTop, stackLo := pre.stackLo,
      env := by show m'.env = _; rw [env']; exact pre.env,
      sp := by show m'.regs _ = _; rw [spE]; exact pre.sp,
      ctx := by show m'.regs _ = _; rw [keep _ ctxP]; exact pre.ctx,
      args := fun r hr => by
        show m'.regs r = _
        rw [regs' r (fun e => hxa (e ▸ hr)) (fun e => hya (e ▸ hr))]; exact pre.args r hr,
      xwords := fun i hi => by
        rw [← pre.xwords i hi]
        simp only [xWord, xExtraWord, ctxWord, mem'],
      ra := by
        have ra := pre.ra
        unfold raOf at ra ⊢
        split
        · rename_i r hr
          rw [hr] at ra
          rw [keep r (by simp [pinned, hr])]; exact ra
        · rename_i hr
          rw [hr] at ra
          rw [mem', spE]; exact ra,
      repr := fun w v h => by rw [viewE]; exact pre.repr w v h,
      arrived := by
        obtain ⟨p, a, b, c⟩ := pre.arrived
        exact ⟨p, a, b, by rw [viewE]; exact c⟩,
      pid := pre.pid, pending := pre.pending,
      sep := ⟨by show (m'.regs _).toNat ≤ _; rw [keep _ heapP, ctxE]; exact s1,
        by rw [ctxE]; exact s2, fun f => by rw [ctxE]; exact s3 f,
        by show _ ≤ (m'.regs _).toNat; rw [keep _ heapP]; exact s4,
        by rw [ctxE]; exact s5,
        fun a ha hlim => s6 a ha (by rwa [ctxE] at hlim)⟩,
      xplace := by
        have h := pre.xplace
        simp only [XExtraPlaced, ctxE] at h ⊢
        exact h,
      aligned := by show ((m'.regs _).toNat + _) % 16 = 0; rw [spE]; exact pre.aligned,
      lo := by show _ ≤ (m'.regs _).toNat; rw [spE]; exact pre.lo,
      hi := by show (m'.regs _).toNat + _ ≤ _; rw [spE]; exact pre.hi,
      limitLo := by rw [ctxE]; exact pre.limitLo,
      limitHi := by show _ ≤ (m'.regs _).toNat; rw [ctxE, spE]; exact pre.limitHi,
      bigLo := pre.bigLo }

/-- The boot state, before the stack check. -/
theorem preCheck_of_init {s0 : MachEv.State W} {f : Nat} (init : EntryInit arch abi prog f s0)
    (xp : XExtraPlaced abi s0) :
    PreCheck arch abi prog runtime s0 s0 := by
  obtain ⟨hf, -, frames, running, entered, ra, env, ctx, pending, big, lo, hi, aligned, limLo,
    limHi, sep⟩ := init
  exact
    { func := rfl, frames := frames, running := running, notEntered := entered,
      stackTop := rfl, stackLo := rfl,
      env := (by rw [hf]; exact env), sp := rfl, ctx := ctx, args := fun _ _ => rfl, xwords := fun _ _ => rfl, ra := ra,
      repr := fun _ _ h => h,
      arrived := ⟨[], .done _, List.take_length, by rw [List.drop_length]; exact .nil⟩, pid := rfl,
      pending := pending, sep := sep,
      xplace := xp, aligned := aligned, lo := lo, hi := hi,
      limitLo := limLo, limitHi := limHi, bigLo := big }

/-- **The stack check of `entry`.** From the boot state at op 0: if the check passes, the run
reaches op 5 with `PreFrame`; if not, it reaches `GrowStack` with `CallSiteOk`, and for every step
the grow row allows, `Jmp back` and the label lead to op 5 with `PreFrame`. -/
theorem entry_probe (runtime : Runtime W) (one : runtime.ArrivalsOk prog.f0Adm)
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (archOk : ArchOk arch) (pok : ProgOk prog) {s0 : MachEv.State W} {f : Nat} (init : EntryInit arch abi prog f s0)
    (xp : XExtraPlaced abi s0)
    {ops : List mach.MachOp} (hops : prog.funcs[s0.func]? = some ops)
    (ok : ProbeOk arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) s0.func ops) :
    let tbl := abiTable (W := W) arch thunkOf unpack exportOf
    (∃ m5, Run arch abi prog tbl runtime s0 [] { s0 with m := m5 } ∧ m5.pc = 5 ∧
        PreFrame arch abi prog runtime s0 { s0 with m := m5 }) ∨
    (∃ mg, Run arch abi prog tbl runtime s0 [] { s0 with m := mg } ∧
      tbl.calleeAt prog s0.func mg.pc = some .grow ∧
      CallSiteOk arch abi prog (tbl.row .grow) .grow { s0 with m := mg } ∧
      ∀ tr sr, RowSat arch abi prog runtime tbl.signals (tbl.row .grow) { s0 with m := mg } tr sr →
        tr = [] ∧ ∃ u, Run arch abi prog tbl runtime sr [] u ∧ u.m.pc = 5 ∧
          PreFrame arch abi prog runtime s0 u) := by
  intro tbl
  obtain ⟨s0r, s1r, spR, ctxR, n, off, nn, cold, back, gl, kc, gs, hspR, hctxR, gspR, gctxR, h0, h1,
    h2, h3, h4, hcold, hg, hjmp, hback, hn, hnn, hnn31, hoff, hgs, g0, g1, p0, p1, a0, a1, d01⟩ :=
    ok.shape
  have pc0 := init.2.1
  have pre0 := preCheck_of_init (runtime := runtime) init xp
  have spP : arch.spReg ∈ pinned arch := by simp [pinned]
  have ctxP : arch.ctxReg ∈ pinned arch := by simp [pinned]
  have sp0 : s0r.val ≠ arch.spReg := fun e => p0 (e ▸ spP)
  have ctx0 : s0r.val ≠ arch.ctxReg := fun e => p0 (e ▸ ctxP)
  -- The probe.
  let m1 := (s0.m.set s0r.val (s0.m.addr spR.val n)).adv
  let m2 := (m1.load64 s1r.val ctxR.val off).adv
  let m3 := (m2.setFlags (some (m2.regs s0r.val, m2.regs s1r.val))).adv
  have e1 : MachEvStep arch abi prog tbl runtime s0 [] { s0 with m := m1 } :=
    .localOp pre0.running hops (.lea (by rw [pc0]; exact h0) g0 gspR) (.of_mem rfl)
  have de1 : Det arch abi prog tbl runtime s0 [] { s0 with m := m1 } :=
    step_local' (s := s0) pok pre0.running hops (.lea (by rw [pc0]; exact h0) g0 gspR) (wkAt_ops (s := s0) hops (by rw [pc0]; exact h0) (by simp [Quiet]))
  have e2 : MachEvStep arch abi prog tbl runtime { s0 with m := m1 } [] { s0 with m := m2 } :=
    .localOp pre0.running hops (.load (by show ops[s0.m.pc + 1]? = _; rw [pc0]; exact h1) g1 gctxR) (.of_mem rfl)
  have de2 : Det arch abi prog tbl runtime { s0 with m := m1 } [] { s0 with m := m2 } :=
    step_local' (s := { s0 with m := m1 }) pok pre0.running hops (.load (by show ops[s0.m.pc + 1]? = _; rw [pc0]; exact h1) g1 gctxR) (wkAt_ops (s := { s0 with m := m1 }) hops (by show ops[s0.m.pc + 1]? = _; rw [pc0]; exact h1) (by simp [Quiet]))
  have e3 : MachEvStep arch abi prog tbl runtime { s0 with m := m2 } [] { s0 with m := m3 } :=
    .localOp pre0.running hops (.cmpRR (by show ops[s0.m.pc + 1 + 1]? = _; rw [pc0]; exact h2) g0 g1) (.of_mem rfl)
  have de3 : Det arch abi prog tbl runtime { s0 with m := m2 } [] { s0 with m := m3 } :=
    step_local' (s := { s0 with m := m2 }) pok pre0.running hops (.cmpRR (by show ops[s0.m.pc + 1 + 1]? = _; rw [pc0]; exact h2) g0 g1) (wkAt_ops (s := { s0 with m := m2 }) hops (by show ops[s0.m.pc + 1 + 1]? = _; rw [pc0]; exact h2) (by simp [Quiet]))
  have regs3 : ∀ r, r ≠ s0r.val → r ≠ s1r.val → m3.regs r = s0.m.regs r := by
    intro r hr0 hr1
    simp [m3, m2, m1, MState.setFlags, MState.adv, MState.load64, MState.set,
      Function.update_of_ne hr0, Function.update_of_ne hr1]
  have mem3 : m3.mem = s0.m.mem := rfl
  have env3 : m3.env = s0.m.env := rfl
  have pc3 : m3.pc = 3 := by simp [m3, m2, m1, MState.setFlags, MState.adv, MState.load64,
    MState.set, pc0]
  -- The compared words.
  have s0w : m2.regs s0r.val = s0.m.regs arch.spReg + -(BitVec.ofNat 64 nn) := by
    simp [m2, m1, MState.adv, MState.load64, MState.set, MState.addr, Function.update_of_ne d01,
      hspR, hn]
  have s1w : m2.regs s1r.val = ctxWord abi s0 .stackLimit := by
    simp [m2, m1, MState.adv, MState.load64, MState.set, MState.addr, hctxR, hoff,
      Function.update_of_ne ctx0.symm]
    rw [pre0.ctx]; rfl
  have spBig := pre0.bigLo
  have spLo := pre0.lo
  have s0Nat : (s0.m.regs arch.spReg + -(BitVec.ofNat 64 nn)).toNat =
      (s0.m.regs arch.spReg).toNat - nn := by
    rw [← sub_eq_add_neg, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show nn < 2 ^ 64 by omega),
      show 2 ^ 64 - nn + (s0.m.regs arch.spReg).toNat =
        ((s0.m.regs arch.spReg).toNat - nn) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by have := (s0.m.regs arch.spReg).isLt; omega)]
  have cond3 : m3.condition .Ult =
      some ((s0.m.regs arch.spReg + -(BitVec.ofNat 64 nn)).ult (ctxWord abi s0 .stackLimit)) := by
    simp [m3, MState.condition, MState.setFlags, MState.adv, cmpCond, s0w, s1w]
  cases hb : (s0.m.regs arch.spReg + -(BitVec.ofNat 64 nn)).ult (ctxWord abi s0 .stackLimit) with
  | false =>
    -- The check passes.
    rw [hb] at cond3
    let m5 := m3.adv.adv
    have e4 : MachEvStep arch abi prog tbl runtime { s0 with m := m3 } [] { s0 with m := m3.adv } :=
      .localOp pre0.running hops (.jccNot (by rw [pc3]; exact h3) cond3) (.of_mem rfl)
    have de4 : Det arch abi prog tbl runtime { s0 with m := m3 } [] { s0 with m := m3.adv } :=
      step_local' (s := { s0 with m := m3 }) pok pre0.running hops (.jccNot (by rw [pc3]; exact h3) cond3) (wkAt_ops (s := { s0 with m := m3 }) hops (by rw [pc3]; exact h3) (by simp [Quiet]))
    have e5 : MachEvStep arch abi prog tbl runtime { s0 with m := m3.adv } [] { s0 with m := m5 } :=
      .localOp pre0.running hops (.label (by show ops[m3.pc + 1]? = _; rw [pc3]; exact h4)) (.of_mem rfl)
    have de5 : Det arch abi prog tbl runtime { s0 with m := m3.adv } [] { s0 with m := m5 } :=
      step_local' (s := { s0 with m := m3.adv }) pok pre0.running hops (.label (by show ops[m3.pc + 1]? = _; rw [pc3]; exact h4)) (wkAt_ops (s := { s0 with m := m3.adv }) hops (by show ops[m3.pc + 1]? = _; rw [pc3]; exact h4) (by simp [Quiet]))
    have check := preCheck_scratch pre0 (m' := m5) s0r.val s1r.val p0 p1 a0 a1
      (fun r hr0 hr1 => regs3 r hr0 hr1) mem3 env3
    have le : (ctxWord abi s0 .stackLimit).toNat ≤ (s0.m.regs arch.spReg).toNat - nn := by
      rw [← s0Nat]; simpa [BitVec.ult] using hb
    have limLo := pre0.limitLo
    refine .inl ⟨m5, ?_, by show m3.pc + 1 + 1 = 5; rw [pc3], ⟨check, ?_⟩⟩
    · have := (Run.single e1 de1).trans ((Run.single e2 de2).trans ((Run.single e3 de3).trans
        ((Run.single e4 de4).trans (Run.single e5 de5))))
      simpa only [List.nil_append] using this
    · show s0.stackLo.toNat + prog.frameSize s0.func + arch.raPush ≤ (m5.regs arch.spReg).toNat
      rw [show m5.regs arch.spReg = s0.m.regs arch.spReg from regs3 _ sp0.symm
        (fun e => p1 (e ▸ spP))]
      have := archOk.raPush_le
      omega
  | true =>
    -- The check fails: `cold_grow`.
    rw [hb] at cond3
    let mg := (m3.goto kc).adv
    have e4 : MachEvStep arch abi prog tbl runtime { s0 with m := m3 } [] { s0 with m := m3.goto kc } :=
      .localOp pre0.running hops (.jccTaken (by rw [pc3]; exact h3) cond3 hcold) (.of_mem rfl)
    have de4 : Det arch abi prog tbl runtime { s0 with m := m3 } [] { s0 with m := m3.goto kc } :=
      step_local' (s := { s0 with m := m3 }) pok pre0.running hops (.jccTaken (by rw [pc3]; exact h3) cond3 hcold) (wkAt_ops (s := { s0 with m := m3 }) hops (by rw [pc3]; exact h3) (by simp [Quiet]))
    have e5 : MachEvStep arch abi prog tbl runtime { s0 with m := m3.goto kc } [] { s0 with m := mg } :=
      .localOp pre0.running hops (.label hcold) (.of_mem rfl)
    have de5 : Det arch abi prog tbl runtime { s0 with m := m3.goto kc } [] { s0 with m := mg } :=
      step_local' (s := { s0 with m := m3.goto kc }) pok pre0.running hops (.label hcold) (wkAt_ops (s := { s0 with m := m3.goto kc }) hops hcold (by simp [Quiet]))
    have pcg : mg.pc = kc + 1 := rfl
    have growAt : prog.opAt s0.func mg.pc = some (.GrowStack gs) := opAt_of hops (by rw [pcg]; exact hg)
    have checkG := preCheck_scratch pre0 (m' := mg) s0r.val s1r.val p0 p1 a0 a1
      (fun r hr0 hr1 => regs3 r hr0 hr1) mem3 env3
    have spG : mg.regs arch.spReg = s0.m.regs arch.spReg :=
      regs3 _ sp0.symm (fun e => p1 (e ▸ spP))
    refine .inr ⟨mg, ?_, by simp [AbiTable.calleeAt, growAt], ?_, ?_⟩
    · have := (Run.single e1 de1).trans ((Run.single e2 de2).trans ((Run.single e3 de3).trans
        ((Run.single e4 de4).trans (Run.single e5 de5))))
      simpa only [List.nil_append] using this
    · -- `CallSiteOk` at the entry SP.
      obtain ⟨ra16, ca16⟩ := archOk.grow_align
      refine ⟨?_, ?_, ?_, ?_, trivial, fun h => by simp [tbl, abiTable, rowOf, entryOf] at h⟩
      · show s0.stackLo.toNat + arch.raPush ≤ (mg.regs arch.spReg).toNat; rw [spG]; have := pre0.limitLo; have := pre0.limitHi; have := archOk.raPush_le; omega
      · show (mg.regs arch.spReg).toNat ≤ s0.stackTop.toNat; rw [spG]; have := pre0.hi; omega
      · show (mg.regs _).toNat % _ = 0
        rw [spG]
        apply Nat.mod_eq_zero_of_dvd
        have h16 : 16 ∣ (s0.m.regs arch.spReg).toNat + arch.raPush :=
          Nat.dvd_of_mod_eq_zero pre0.aligned
        exact (Nat.dvd_add_left (Nat.dvd_of_mod_eq_zero ra16)).mp
          (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero ca16) h16)
      · exact (regs3 arch.ctxReg ctx0.symm (fun e => p1 (e ▸ ctxP))).trans pre0.ctx
    · intro tr sr sat
      obtain ⟨gr, htr, msgs, sig, -, args⟩ := grow_row sat checkG.pending
      refine ⟨htr, ?_⟩
      obtain ⟨frame, hgrow, hlim, hlimLo⟩ := gr.limit
      have hfr : frame = gs := by
        rw [show ({ s0 with m := mg } : MachEv.State W).func = s0.func from rfl,
          show ({ s0 with m := mg } : MachEv.State W).m.pc = mg.pc from rfl, growAt] at hgrow
        injection hgrow with e
        injection e with e'
        exact e'.symm
      subst hfr
      let mu := (sr.m.goto 4).adv
      have funcR : sr.func = s0.func := gr.func
      have eJ : MachEvStep arch abi prog tbl runtime sr [] { sr with m := sr.m.goto 4 } :=
        .localOp gr.running (by rw [funcR]; exact hops)
          (.jmp (by rw [gr.pc]; exact hjmp) hback) (.of_mem rfl)
      have deJ : Det arch abi prog tbl runtime sr [] { sr with m := sr.m.goto 4 } :=
        step_local' (s := sr) pok gr.running (by rw [funcR]; exact hops)
          (.jmp (by rw [gr.pc]; exact hjmp) hback) (wkAt_ops (s := sr) (by rw [funcR]; exact hops) (by rw [gr.pc]; exact hjmp) (by simp [Quiet]))
      have eL : MachEvStep arch abi prog tbl runtime { sr with m := sr.m.goto 4 } []
          { sr with m := mu } :=
        .localOp gr.running (by rw [funcR]; exact hops) (.label h4) (.of_mem rfl)
      have deL : Det arch abi prog tbl runtime { sr with m := sr.m.goto 4 } []
          { sr with m := mu } :=
        step_local' (s := { sr with m := sr.m.goto 4 }) pok gr.running (by rw [funcR]; exact hops) (.label h4) (wkAt_ops (s := { sr with m := sr.m.goto 4 }) (by rw [funcR]; exact hops) h4 (by simp [Quiet]))
      have runU : Run arch abi prog tbl runtime sr [] { sr with m := mu } := by
        simpa only [List.nil_append] using (Run.single eJ deJ).trans (Run.single eL deL)
      refine ⟨{ sr with m := mu }, runU, rfl, ?_⟩
      -- `PreFrame` after the grow.
      have spU : sr.m.regs arch.spReg = s0.m.regs arch.spReg := by rw [gr.sp]; exact spG
      have viewU : ∀ w v, FullRepr (heapView arch prog s0) w v →
          FullRepr (heapView arch prog { sr with m := mu }) w v := fun w v h =>
        gr.repr w v (checkG.repr w v h)
      have limHi := pre0.limitHi
      have ctxG : ctxWord abi ({ s0 with m := mg } : MachEv.State W) .stackLimit =
          ctxWord abi s0 .stackLimit := by
        show mg.mem.read64 _ = _; rw [show mg.mem = s0.m.mem from mem3]; rfl
      rw [ctxG] at hlim
      have hiG := pre0.hi
      have topLt := s0.stackTop.isLt
      have hlimLo' : s0.stackLo.toNat + abi.stackGuard + 16 ≤ (ctxWord abi sr .stackLimit).toNat := hlimLo
      have stLo : sr.stackLo = s0.stackLo := gr.stackLo
      have stTop : sr.stackTop = s0.stackTop := gr.stackTop
      exact
        { func := funcR, frames := by rw [gr.frames]; exact pre0.frames,
          running := gr.running, notEntered := by rw [gr.entered]; exact pre0.notEntered,
          stackTop := gr.stackTop, stackLo := gr.stackLo, env := gr.env, sp := spU,
          ctx := by
            show sr.m.regs arch.ctxReg = sr.proc.ctxAddr
            rw [gr.ctxReg, gr.ctxAddr]; exact checkG.ctx,
          args := fun r hr => by
            show sr.m.regs r = _; rw [gr.kept r (archOk.args_grow r hr)]; exact checkG.args r hr,
          xwords := fun i hi => by
            rw [← checkG.xwords i hi]
            exact rowSat_xWord_keep sat (by simp [tbl, abiTable, rowOf, entryOf])
              (fun _ => by simp [tbl, abiTable, rowOf, entryOf])
              (fun _ => by simp [tbl, abiTable, rowOf, entryOf]) checkG.xplace i hi,
          ra := by
            have ra := checkG.ra
            unfold raOf at ra ⊢
            split
            · rename_i r hr
              rw [hr] at ra
              show sr.m.regs r = _; rw [gr.kept r (archOk.ra_grow r hr)]; exact ra
            · rename_i hr
              rw [hr] at ra
              show sr.m.mem.read64 (sr.m.regs arch.spReg) = _
              have inS : InStack arch ({ s0 with m := mg } : MachEv.State W)
                  (mg.regs arch.spReg).toNat := ⟨le_refl _, by
                    show _ ≤ s0.stackTop.toNat; rw [spG]
                    rcases archOk.ra with ⟨-, -, h8⟩ | ⟨_, _, hr', -⟩
                    · omega
                    · rw [hr] at hr'; cases hr'⟩
              have al : (mg.regs arch.spReg).toNat % 8 = 0 := by
                rw [spG]; have := pre0.aligned
                rcases archOk.ra with ⟨-, -, h8⟩ | ⟨_, _, hr', -⟩
                · omega
                · rw [hr] at hr'; cases hr'
              have := gr.stack _ inS al
              rw [bv_ofNat_toNat] at this
              rw [spU, ← spG, this]; exact ra,
          repr := viewU,
          arrived := ⟨msgs, sig, gr.mailbox, args⟩,
          pid := gr.pid,
          pending := by rw [gr.pending]; exact checkG.pending,
          sep := gr.sep checkG.sep,
          xplace := gr.xplace checkG.xplace,
          aligned := by show ((sr.m.regs _).toNat + _) % 16 = 0; rw [spU]; exact pre0.aligned,
          lo := by show sr.stackLo.toNat ≤ (sr.m.regs _).toNat; rw [spU, stLo]; exact pre0.lo,
          hi := by show (sr.m.regs _).toNat + _ ≤ sr.stackTop.toNat; rw [spU, stTop]; exact pre0.hi,
          limitLo := by show sr.stackLo.toNat + abi.stackGuard + 16 ≤ (ctxWord abi sr .stackLimit).toNat; rw [stLo]; exact hlimLo',
          limitHi := by
            show (ctxWord abi sr .stackLimit).toNat ≤ (sr.m.regs arch.spReg).toNat
            rw [spU]; omega,
          bigLo := by show _ ≤ sr.stackLo.toNat; rw [stLo]; exact pre0.bigLo,
          fits := by
            show sr.stackLo.toNat + prog.frameSize sr.func + arch.raPush ≤ (sr.m.regs arch.spReg).toNat
            rw [spU, stLo, funcR]
            have : frame.val ≤ (frame.val + 15) / 16 * 16 := by omega
            have := archOk.raPush_le
            omega }

end BeamcProofs.Sim.F0

/-
`StepEncoded` on the F0 instance (first-step PR of the `encodedSteps` plan, r3): the shape is met
on the real data of the certified build's run (`stepsF0` / `stepsF0A64`, `stF0` / `stF0A64`), for
every step of both ISAs, given the byte facts `verify_encoded` checks at the step's
address (step addresses are a parameter `addr` and label addresses a parameter `lpc`, bound to the
validator's output; no lemma reads `Step.off`).

* `f0_stepsCover_x86` / `f0_stepsCover_a64`: the encoder's steps tile every function's ops.
* Step classes, each with its `StepEncoded` lemma, and `f0_{x86,a64}_step_classes` (decided):
  every step of F0 is one of them.
  - kind 0 (`emit_op`, `StepEncodedOp.lean`);
  - no effect op (frame / control steps, split 0, empty run; includes the count-1 kind-8 pairs);
  - the `cbz` pairs (A64): `CmpRI x0, 0` + `Jcc Eq`, both in the prefix, the flags dead on every
    path out of the step (`groupFlagsDead`, decided): the `cbz` word runs to the label's address
    (`lpc`) or on, with the flag write dropped;
  - the `test` sites (x86): `CmpRI r0, 0` as `test rax, rax`;
  - the `Return` sites: `b` / `jmp` to a stub that starts with `emit_op`'s bytes for the `MovRI`;
  - the `CallImm` / `Yield` sites: `bl` / `call` to a stub running the prefix; the run ends with
    the link done (`a64Linked`: `x30` = the site's return address; `x86Pushed`: that address
    pushed), which is the end relation the tail's call edge starts from;
  - an inline kind-1 op (A64 yield resume `Load`), the `stp` pair (A64 `module_info/1`).
  - the x86 `module_info/1` yield step `[Store rax [rsp], MovRR rdi r15, CallRt]`: the stub runs
    the `Store` after the `call`'s push, at `[rsp + 8]`; push and store commute
    (`store_push`, `write64_comm_far`).
-/
import BeamcProofs.Sim.MachToIsa.StepEncodedOp
import BeamcProofs.Sim.MachToIsa.F0EncodeWitness
import BeamcProofs.Sim.MachToIsa.F0FusedShape
import BeamcProofs.Sim.MachToIsa.A64BlockCore
import BeamcProofs.Sim.MachToIsa.F0SiteWitness
import BeamcProofs.Sim.MachToIsa.A64Call

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.StepEncodedF0

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.A64 BeamcProofs.Sim BeamcProofs.Spec.Mach BeamcProofs.Top
  BeamcProofs.Top.F0.RunData

set_option maxRecDepth 100000

/-- The steps and ops of function `i`. -/
def fnSteps (steps : alloc.vec.Vec (alloc.vec.Vec EncStep)) (i : Nat) : List EncStep :=
  ((steps.val.map (·.val))[i]?).getD []

def fnOps (p : BeamcCore.Mach.mach.PhysMachProgram) (i : Nat) : List mach.MachOp :=
  ((p.functions.val.map (·.ops.val))[i]?).getD []

/-! ## The steps tile the ops -/

theorem f0_stepsCover_x86 :
    [0, 1, 2].all (fun i => stepsCover (fnOps stF0.mach i).length (fnSteps stepsF0 i) 0) = true := by
  decide +kernel

theorem f0_stepsCover_a64 :
    [0, 1, 2].all (fun i => stepsCover (fnOps stF0A64.mach i).length (fnSteps stepsF0A64 i) 0)
      = true := by
  decide +kernel

/-! ## Dead flags after the `cbz` groups -/

/-- The AArch64 pair steps that fuse `CmpRI` + `Jcc` (`module_info/0` op 8, `module_info/1` op 9):
each is kind 8, count 2, and the flags are dead on every path out of it (prefix = the whole
step). -/
theorem f0_a64_cbz_flagsDead :
    [(1, 8), (2, 9)].all (fun (i, k) => (fnSteps stepsF0A64 i).any fun st =>
      st.first.val == k && st.count.val == 2 && st.kind.val == 8 &&
        groupFlagsDead (fnOps stF0A64.mach i) st 2) = true := by
  decide +kernel

/-! ## Dropping a flags-only prefix over no words -/

theorem regsRel_dropFlags {m : MState} {s : A64St} (h : RegsRel m s) : RegsRel m.dropFlags s :=
  ⟨fun r hr => h.tracked r hr, fun a b hab => by simp [MState.dropFlags] at hab, h.sp, h.mem,
    fun ov hov => by simp [MState.dropFlags] at hov, fun src hs => by simp [MState.dropFlags] at hs,
    h.x17, h.flagless⟩

theorem dropFlags_effCmp (a : Nat) (v : BitVec 64) (m : MState) :
    (effCmp a v m).dropFlags = m.dropFlags := by
  simp [effCmp, MState.setFlags, MState.dropFlags]

/-- `CmpRI a 0` + `Jcc c l` (`c` = `Eq` for `cbz`, `Ne` for `cbnz`) fused into one `cbz` / `cbnz`
word on `a`, the flag write dropped: the run from `addr` goes to the label's address `lpc l` when
the Mach condition holds after the compare, else to `addr + 4`. -/
theorem a64_cbz_groupRun {code : List Std.U8} {lpc : Nat → Nat} {addr : Nat} {w : BitVec 32}
    {nz : Bool} {rt : Reg} {imm19 : BitVec 19} {a : Std.U8} {imm : Std.I32} {c : mach.Cond}
    {l : Std.U32} (hc : CodeAt code addr [w]) (hd : decodeA64 w = some (.cbz nz rt imm19))
    (ht : brTarget addr imm19.toInt = some (lpc l.val)) (hrt : rt.toNat = a.val)
    (ha : A64Tracked a.val) (h31 : a.val < 31) (hi : imm.bv = 0)
    (hcond : c = if nz then .Ne else .Eq) :
    GroupRunTo (a64LTS code) (·.pc) RegsRel RegsRel addr
      (groupEff [.CmpRI a imm, .Jcc c l] { flags := true }) (PreOps [.CmpRI a imm, .Jcc c l])
      (groupExit lpc [.CmpRI a imm, .Jcc c l] (addr + 4)) := by
  intro s m hpc hrel _
  have hpc' : s.pc = addr := hpc
  have hne : rt ≠ 31 := by
    intro h; rw [h] at hrt; simp at hrt; omega
  have hx : s.rz rt = m.regs a.val := by
    simp only [A64St.rz, hne, ite_false, hrt]; exact hrel.tracked a.val ha
  have hsx : (imm.bv.signExtend 64 : BitVec 64) = 0 := by rw [hi]; rfl
  have hcnd : (effOps [.CmpRI a imm, .Jcc c l] m).condition c = some (cbTaken nz (s.rz rt)) := by
    simp only [effOps, effOp, effCmp]
    rw [MState.condition_of_flags _ c (by subst hcond; cases nz <;> simp)
      (a := m.regs a.val) (b := imm.bv.signExtend 64) (by simp [MState.setFlags])]
    rw [hx, hsx, hcond]
    cases nz <;> simp [cmpCond, cbTaken] <;>
      first
      | rfl
      | (simp only [bne, Bool.not_not]; rfl)
      | (cases h0 : decide (m.regs a.val = 0#64) <;> simp_all [bne])
  have hrel' : ∀ t, RegsRel (groupEff [.CmpRI a imm, .Jcc c l] { flags := true } m)
      { s with pc := t } := by
    intro t
    rw [groupEff_flags]
    simp only [effOps, effOp]
    rw [dropFlags_effCmp]
    exact regsRel_dropFlags hrel
  have hexit : groupExit lpc [.CmpRI a imm, .Jcc c l] (addr + 4) m =
      if cbTaken nz (s.rz rt) = true then lpc l.val else addr + 4 := by
    simp only [groupExit, List.getLast?_cons_cons, List.getLast?_singleton, hcnd, Option.some.injEq]
  rw [← hpc'] at ht
  cases hb : cbTaken nz (s.rz rt)
  · refine ⟨s.adv, star_one (a64_step (codeAt_head (hpc' ▸ hc)) hd (ExecA64.cbzNot hb)), ?_,
      hrel' _⟩
    rw [hexit, hb]; simp [A64St.adv, hpc']
  · refine ⟨{ s with pc := lpc l.val },
      star_one (a64_step (codeAt_head (hpc' ▸ hc)) hd (ExecA64.cbzTaken hb ht)), ?_, hrel' _⟩
    rw [hexit, hb]; simp

/-! ## Kind-0 steps -/

/-- Every kind-0 step of the F0 run covers exactly one op, on both ISAs. -/
theorem f0_kind0_single : ∀ i, i < 3 →
    (fnSteps stepsF0 i).all (fun st => st.kind.val != 0 || st.count.val == 1) = true ∧
      (fnSteps stepsF0A64 i).all (fun st => st.kind.val != 0 || st.count.val == 1) = true := by
  intro i hi
  interval_cases i <;> exact ⟨by decide +kernel, by decide +kernel⟩

theorem count_of_kind0 {l : List EncStep} {st : EncStep}
    (h : l.all (fun st => st.kind.val != 0 || st.count.val == 1) = true) (hst : st ∈ l)
    (hk : st.kind.val = 0) : st.count.val = 1 := by
  have := List.all_eq_true.1 h st hst
  simpa [hk] using this

theorem fnOps_mem {p : BeamcCore.Mach.mach.PhysMachProgram} {i : Nat} {op : mach.MachOp}
    (h : op ∈ fnOps p i) : ∃ f ∈ p.functions.val, op ∈ f.ops.val := by
  unfold fnOps at h
  cases hi : (p.functions.val.map (·.ops.val))[i]? with
  | none => simp [hi] at h
  | some l =>
    rw [hi, Option.getD_some] at h
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hi)
    exact ⟨f, hf, h⟩

/-- **F0, AArch64, kind 0**: every kind-0 step of `module_info/0` / `module_info/1` / `f/0` meets
`StepEncoded` at an address where the text holds `emit_op`'s bytes for its op. -/
theorem f0_a64_stepEncoded_kind0 (code : List Std.U8) (i : Nat) (addr : EncStep → Nat)
    (run : Nat → List mach.MachOp → List mach.MachOp → Drop → Prop) (hi : i < 3) :
    ∀ st ∈ fnSteps stepsF0A64 i, st.kind.val = 0 →
      (∀ op, stepOps (fnOps stF0A64.mach i) st = [op] → EffectOp op → A64EmitsAt code (addr st) op) →
      StepEncoded (a64BlockAt code) run (fnOps stF0A64.mach i) (addr st) st := by
  intro st hst hk he
  have hc := count_of_kind0 (f0_kind0_single i hi).2 hst hk
  exact a64_stepEncoded_kind0 (fun op hop hE =>
    have ⟨f, hf, hm⟩ := fnOps_mem hop
    F0EncodeWitness.f0_stF0A64_encodedA64 f hf op hm hE) hk hc he

/-- **F0, x86-64, kind 0**. -/
theorem f0_x86_stepEncoded_kind0 (code : List Std.U8) (i : Nat) (addr : EncStep → Nat)
    (run : Nat → List mach.MachOp → List mach.MachOp → Drop → Prop) (hi : i < 3) :
    ∀ st ∈ fnSteps stepsF0 i, st.kind.val = 0 →
      (∀ op, stepOps (fnOps stF0.mach i) st = [op] → EffectOp op → X86EmitsAt code (addr st) op) →
      StepEncoded (x86BlockAt code) run (fnOps stF0.mach i) (addr st) st := by
  intro st hst hk he
  have hc := count_of_kind0 (f0_kind0_single i hi).1 hst hk
  exact x86_stepEncoded_kind0 (fun op hop hE =>
    have ⟨f, hf, hm⟩ := fnOps_mem hop
    F0EncodeWitness.f0_stF0_encodedX86 f hf op hm hE) hk hc he

/-! ## AArch64 groups: frame / control steps and the `cbz` pairs -/

/-- The `cbz` / `cbnz` bit for a fused `Jcc c`: set for `Ne` (`cbnz`). -/
def cbzNz : mach.Cond → Bool
  | .Ne => true
  | _ => false

/-- A `CmpRI` + `Jcc Eq` / `Jcc Ne` pair on a fragment register compared with 0, the flags dead
on every path out of it (the `cbz` / `cbnz` fusion). -/
def cbzStep (ops : List mach.MachOp) (st : EncStep) : Bool :=
  match stepOps ops st with
  | [.CmpRI a imm, .Jcc c _] => groupFlagsDead ops st 2 && decide (2 ≤ st.count.val) &&
      imm.bv == 0 && decide (a.val < 31 ∧ a.val ≠ 16 ∧ a.val ≠ 17) &&
      (match c with | .Eq | .Ne => true | _ => false)
  | _ => false

theorem a64_stepEncoded_cbz {code : List Std.U8} {lpc : Nat → Nat} {ops : List mach.MachOp}
    {addr : Nat} {st : EncStep} (hk : st.kind.val ≠ 0) (hb : cbzStep ops st = true)
    (hw : ∀ a imm c l, stepOps ops st = [.CmpRI a imm, .Jcc c l] → ∃ w rt imm19,
      CodeAt code addr [w] ∧ decodeA64 w = some (.cbz (cbzNz c) rt imm19) ∧
      brTarget addr imm19.toInt = some (lpc l.val) ∧ rt.toNat = a.val) :
    StepEncoded (a64BlockAt code) (a64GroupRunP code lpc) ops addr st := by
  unfold cbzStep at hb
  split at hb
  · next a imm c l hops =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
      obtain ⟨⟨⟨⟨hfd, hcnt⟩, hi⟩, htr⟩, hc⟩ := hb
      obtain ⟨w, rt, imm19, hcw, hd, ht, hrt⟩ := hw a imm c l hops
      have hi' : imm.bv = 0 := hi
      have hcond : c = if (cbzNz c) then .Ne else .Eq := by
        cases c <;> simp_all [cbzNz]
      unfold StepEncoded
      simp only [hk, ↓reduceIte]
      have h2 : (stepOps ops st).take 2 = stepOps ops st := by rw [hops]; rfl
      have hd2 : (stepOps ops st).drop 2 = [] := by rw [hops]; rfl
      refine ⟨2, hcnt, by rw [hd2]; simp, by rw [h2, hops]; rfl, { flags := true },
        by simp [dropOk, hfd], ?_⟩
      rw [h2, hops]
      exact ⟨addr + 4, groupRunTo_mono
        (a64_cbz_groupRun hcw hd ht hrt (.inl htr) htr.1 hi' hcond) fun _ _ h => .inl h⟩
  · exact absurd hb (by simp)

theorem a64_stepEncoded_noEffect {code : List Std.U8} {lpc : Nat → Nat} {ops : List mach.MachOp}
    {addr : Nat} {st : EncStep} (hk : st.kind.val ≠ 0) (hn : noEffectStep ops st = true) :
    StepEncoded (a64BlockAt code) (a64GroupRunP code lpc) ops addr st :=
  stepEncoded_noEffect hk hn
    (a64GroupRunP_of rfl (groupRun_mono (groupRun_nil _ _ _ _) fun _ _ h => .inl h))

/-! ### Sites through a `b` / `jmp` to a stub (the `Return` site) -/

/-- A site that jumps (no link) to a stub whose first bytes are `emit_op`'s for `op`: the run from
the site's address reaches the end of those bytes with `op`'s effect. -/
theorem a64_branchStub_groupRun {code : List Std.U8} {addr stub : Nat} {w : BitVec 32}
    {imm : BitVec 26} {op : mach.MachOp} (hc : CodeAt code addr [w])
    (hd : decodeA64 w = some (.branch false imm)) (ht : brTarget addr imm.toInt = some stub)
    (hs : Straight op) (hf : EncodedA64 op) (he : A64EmitsAt code stub op) :
    ∃ tailPc, GroupRun (a64LTS code) (·.pc) RegsRel RegsRel addr (groupEff [op] {})
      (PreOps [op]) tailPc := by
  obtain ⟨ws, hcode, blk⟩ := a64BlockAt_of_emits hs hf he
  refine ⟨stub + 4 * ws.length, fun s m hpc hrel hpre => ?_⟩
  have hpc' : s.pc = addr := hpc
  have h1 := a64_b_run (s := s) (by rw [hpc']; exact hc) hd (by rw [hpc']; exact ht)
  obtain ⟨s', run2, pc2, rel2⟩ := blk code stub { s with pc := stub } m hcode rfl hrel hpre.1
  refine ⟨s', star_trans0 h1 run2, pc2, ?_⟩
  rw [groupEff_none]
  simpa [effOps] using rel2

theorem x86_jmpStub_groupRun {code : List Std.U8} {addr stub : Nat} {d : BitVec 32}
    {op : mach.MachOp} (hc : X86BytesAt code addr (jmp32Bytes d))
    (ht : x86Target addr 5 d = some stub)
    (hs : Straight op) (hf : EncodedX86 op) (he : X86EmitsAt code stub op) :
    ∃ tailPc, GroupRun (x86LTS code) (·.pc) RegsRelX86 RegsRelX86 addr (groupEff [op] {})
      (PreOps [op]) tailPc := by
  obtain ⟨bs, hcode, blk⟩ := x86BlockAt_of_emits hs hf he
  refine ⟨stub + bs.length, fun s m hpc hrel hpre => ?_⟩
  have hpc' : s.pc = addr := hpc
  have h1 := x86_tailJmpFunc_run code s d stub (by rw [hpc']; exact hc) (by rw [hpc']; exact ht)
  obtain ⟨s', run2, pc2, rel2⟩ := blk code { s with pc := stub } m hcode hrel hpre.1
  refine ⟨s', star_trans0 h1 run2, by show s'.pc = _; rw [pc2], ?_⟩
  rw [groupEff_none]
  simpa [effOps] using rel2

/-- The `Return` site's step: `MovRI` then `FrameExit` and `Ret` (the tail, `MachEv`'s). -/
def retSiteStep (ops : List mach.MachOp) (st : EncStep) : Bool :=
  match stepOps ops st with
  | [.MovRI _ _, .FrameExit _, .Ret] => decide (1 ≤ st.count.val)
  | _ => false

theorem stepEncoded_retSite {block : Nat → mach.MachOp → Prop}
    {run : Nat → List mach.MachOp → List mach.MachOp → Drop → Prop} {ops : List mach.MachOp}
    {addr : Nat} {st : EncStep} (hk : st.kind.val ≠ 0) (hb : retSiteStep ops st = true)
    (hrun : ∀ op, (stepOps ops st).head? = some op → run addr [op] ((stepOps ops st).drop 1) {}) :
    StepEncoded block run ops addr st := by
  unfold retSiteStep at hb
  split at hb
  · next d imm fs hops =>
      simp only [decide_eq_true_eq] at hb
      unfold StepEncoded
      simp only [hk, ↓reduceIte]
      have ht1 : (stepOps ops st).take 1 = [.MovRI d imm] := by rw [hops]; rfl
      refine ⟨1, hb, ?_, by rw [ht1]; rfl, {}, by simp [dropOk], ?_⟩
      · rw [hops]
        intro op hop
        simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil,
          or_false] at hop
        rcases hop with rfl | rfl <;> simp [EffectOp]
      · rw [ht1]
        exact hrun _ (by rw [hops]; rfl)
  · exact absurd hb (by simp)

/-! ### Sites through a `bl` / `call` to a stub (`CallImm`, `Yield`)

The site's `bl` (AArch64) writes the return address into `x30` and x86-64's `call` pushes it
before the stub runs the prefix, so the run ends related to the prefix's effect *with that link
done* (`a64Linked` / `x86Pushed`): the tail's call edge (`MachEv`'s) starts from there. -/

theorem regsRel_link {m : MState} {s : A64St} (h : RegsRel m s) (t : Nat) (ra : BitVec 64) :
    RegsRel (m.set 30 ra) { s with pc := t, x := Function.update s.x 30 ra } := by
  refine { h with tracked := fun r hr => ?_, sp := ?_, x17 := ?_ }
  · by_cases h30 : r = 30
    · subst h30; simp [MState.set]
    · simp [MState.set, Function.update_of_ne h30, h.tracked r hr]
  · simp [MState.set, Function.update, h.sp]
  · simp [MState.set, Function.update, h.x17]

/-- The words at `p` run `ops` in order, ending at `q` (each op's `emit_op` words). -/
def A64Seq (code : List Std.U8) : Nat → List mach.MachOp → Nat → Prop
  | p, [], q => p = q
  | p, op :: ops, q => ∃ ws, CodeAt code p ws ∧ BlockA64 ws (effOp op) (EffPre op) ∧
      A64Seq code (p + 4 * ws.length) ops q

theorem a64Seq_run {code : List Std.U8} :
    ∀ (ops : List mach.MachOp) (p q : Nat), A64Seq code p ops q → ∀ (s : A64St) (m : MState),
      s.pc = p → RegsRel m s → PreOps ops m →
      ∃ s', Star (a64LTS code) s [] s' ∧ s'.pc = q ∧ RegsRel (effOps ops m) s'
  | [], p, q, h, s, m, hpc, hrel, _ => ⟨s, Spec.Mach.Star.refl (L := a64LTS code) (s := s), hpc.trans h, hrel⟩
  | op :: ops, p, q, ⟨ws, hc, blk, rest⟩, s, m, hpc, hrel, ⟨hpre, hpres⟩ => by
      obtain ⟨s1, r1, pc1, rel1⟩ := blk code p s m hc hpc hrel hpre
      obtain ⟨s2, r2, pc2, rel2⟩ := a64Seq_run ops _ q rest s1 (effOp op m) pc1 rel1 hpres
      exact ⟨s2, star_trans0 r1 r2, pc2, rel2⟩

/-- Ops that neither read nor write `x30`: their effect commutes with setting it. -/
def noX30 : mach.MachOp → Bool
  | .MovRI d _ => d.val != 30
  | .MovRR d s => d.val != 30 && s.val != 30
  | .Store r b _ => r.val != 30 && b.val != 30
  | _ => false

theorem effOp_set30 {op : mach.MachOp} (h : noX30 op = true) (m : MState) (ra : BitVec 64) :
    effOp op (m.set 30 ra) = (effOp op m).set 30 ra ∧ (EffPre op m → EffPre op (m.set 30 ra)) := by
  cases op <;> simp only [noX30, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.false_eq_true] at h <;>
    refine ⟨?_, fun _ => by simp [EffPre]⟩
  · rename_i d s
    simp only [effOp, MState.set]
    rw [Function.update_of_ne h.2]
    congr 1
    exact Function.update_comm (Ne.symm h.1) _ _ _
  · rename_i d imm
    simp only [effOp, MState.set]
    congr 1
    exact Function.update_comm (Ne.symm h) _ _ _
  · rename_i r b off
    simp only [effOp, MState.store64, MState.set, MState.addr]
    rw [Function.update_of_ne h.1, Function.update_of_ne h.2]

theorem effOps_set30 : ∀ (ops : List mach.MachOp), ops.all noX30 = true → ∀ (m : MState) (ra : BitVec 64),
    effOps ops (m.set 30 ra) = (effOps ops m).set 30 ra ∧
      (PreOps ops m → PreOps ops (m.set 30 ra))
  | [], _, _, _ => ⟨rfl, id⟩
  | op :: ops, h, m, ra => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      obtain ⟨e1, p1⟩ := effOp_set30 h.1 m ra
      obtain ⟨e2, p2⟩ := effOps_set30 ops h.2 (effOp op m) ra
      refine ⟨by simp only [effOps]; rw [e1, e2], fun ⟨hp, hps⟩ => ⟨p1 hp, ?_⟩⟩
      rw [e1]; exact p2 hps

/-- A `bl` site to a stub running `pre`: the run ends `a64Linked` to the prefix's effect. -/
theorem a64_linkStub_groupRun {code : List Std.U8} {addr stub q : Nat} {w : BitVec 32}
    {imm : BitVec 26} {pre : List mach.MachOp} (hc : CodeAt code addr [w])
    (hd : decodeA64 w = some (.branch true imm)) (ht : brTarget addr imm.toInt = some stub)
    (hx : pre.all noX30 = true) (hseq : A64Seq code stub pre q) :
    GroupRun (a64LTS code) (·.pc) RegsRel (a64Linked (addr + 4)) addr (groupEff pre {})
      (PreOps pre) q := by
  intro s m hpc hrel hpre
  have hpc' : s.pc = addr := hpc
  have h1 := a64_bl_run (s := s) (by rw [hpc']; exact hc) hd (by rw [hpc']; exact ht)
  set ra := BitVec.ofNat 64 (s.pc + 4)
  have hra : BitVec.ofNat 64 (addr + 4) = ra := by rw [← hpc']
  obtain ⟨e, pp⟩ := effOps_set30 pre hx m ra
  obtain ⟨s', r2, pc2, rel2⟩ := a64Seq_run pre stub q hseq _ (m.set 30 ra) rfl
    (regsRel_link hrel stub ra) (pp hpre)
  refine ⟨s', star_trans0 h1 r2, pc2, ?_⟩
  unfold a64Linked
  rw [hra, groupEff_none, ← e]
  exact rel2

/-- The code at `p` holds `emit_op`'s bytes for each of `ops` in turn (from an empty emitter, as
`verify_encoded` re-emits them), ending at `q`. -/
def A64EmitsSeq (code : List Std.U8) : Nat → List mach.MachOp → Nat → Prop
  | p, [], q => p = q
  | p, op :: ops, q => p ≤ code.length ∧ ∃ bs : List Std.U8,
      (∀ r, encode.aarch64.emit_op ⟨alloc.vec.Vec.new _⟩ a64OpsState0 (oneOp op) 0#usize 0#u32 =
        .ok r → r.2.1.buf.val = bs) ∧
      bs <+: code.drop p ∧ A64EmitsSeq code (p + bs.length) ops q

theorem a64Seq_of_emits {code : List Std.U8} :
    ∀ (ops : List mach.MachOp) (p q : Nat), (∀ op ∈ ops, Straight op ∧ EncodedA64 op) →
      A64EmitsSeq code p ops q → A64Seq code p ops q
  | [], p, q, _, h => h
  | op :: ops, p, q, hops, ⟨hl, bs, hbs, hp, rest⟩ => by
      have ⟨hs, hf⟩ := hops op (List.mem_cons_self ..)
      obtain ⟨e', ws, run, buf, blk⟩ := a64_emit_op_block ⟨alloc.vec.Vec.new _⟩ a64OpsState0
        (oneOp op) 0#usize 0#u32 op (oneOp_get op) hs hf
        (by
          intro d s next _ h
          have hn : (oneOp op).val[(0#usize : Std.Usize).val + 1]? = none := rfl
          rw [hn] at h
          exact absurd h (by simp))
        (by simp [alloc.vec.Vec.new]; scalar_tac)
      have hb : bs = (ws.map le32).flatten := by
        rw [← hbs _ run]; simpa [alloc.vec.Vec.new] using buf
      subst hb
      refine ⟨ws, codeAt_of_prefix hp hl, blk, ?_⟩
      rw [← flat_len]
      exact a64Seq_of_emits ops _ q (fun o ho => hops o (List.mem_cons_of_mem _ ho)) rest

/-- A site step's straight prefix: one or two effect ops before the call (`CallFunc` / `CallRt`,
the tail, `MachEv`'s). -/
def sitePre : List mach.MachOp → Option (List mach.MachOp)
  | [a, .CallFunc _ _] | [a, .CallRt _ _] => some [a]
  | [a, b, .CallFunc _ _] | [a, b, .CallRt _ _] => some [a, b]
  | _ => none

theorem sitePre_spec {l pre : List mach.MachOp} (h : sitePre l = some pre) :
    pre.length + 1 = l.length ∧ l.take pre.length = pre ∧
      (∀ op ∈ l.drop pre.length, ¬ EffectOp op) ∧ callHead (l.drop pre.length) = true := by
  unfold sitePre at h
  split at h <;> (try simp at h) <;> (obtain rfl := h) <;> simp [EffectOp, callHead]

/-- A `bl` site's step whose prefix ops are effect ops that leave `x30` alone. -/
def linkSiteStep (ops : List mach.MachOp) (st : EncStep) : Bool :=
  match sitePre (stepOps ops st) with
  | some pre => pre.all (fun op => effectOpB op && noX30 op) &&
      decide (pre.length ≤ st.count.val)
  | none => false

theorem a64_stepEncoded_linkSite {code : List Std.U8} {lpc : Nat → Nat} {ops : List mach.MachOp}
    {addr : Nat}
    {st : EncStep} (hk : st.kind.val ≠ 0) (hb : linkSiteStep ops st = true)
    (hrun : ∀ pre, sitePre (stepOps ops st) = some pre → ∃ w imm stub q,
      CodeAt code addr [w] ∧ decodeA64 w = some (.branch true imm) ∧
      brTarget addr imm.toInt = some stub ∧ A64Seq code stub pre q) :
    StepEncoded (a64BlockAt code) (a64GroupRunP code lpc) ops addr st := by
  unfold linkSiteStep at hb
  split at hb
  · next pre hpre =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨_, htake, htail, hcall⟩ := sitePre_spec hpre
      have hE : pre.all effectOpB = true := by
        simp only [List.all_eq_true, Bool.and_eq_true] at hb ⊢
        exact fun op ho => (hb.1 op ho).1
      unfold StepEncoded
      simp only [hk, ↓reduceIte]
      refine ⟨pre.length, hb.2, htail, by rw [htake]; exact prefixOk_of_all hE, {},
        by simp [dropOk], ?_⟩
      rw [htake]
      obtain ⟨w, imm, stub, q, hc, hd, ht, hseq⟩ := hrun pre hpre
      have hx : pre.all noX30 = true := by
        simp only [List.all_eq_true, Bool.and_eq_true] at hb ⊢
        exact fun op ho => (hb.1 op ho).2
      exact a64GroupRunP_of hE (groupRun_mono (a64_linkStub_groupRun hc hd ht hx hseq)
        fun _ _ h => .inr ⟨hcall, h⟩)
  · exact absurd hb (by simp)

/-- A non-kind-0 step of one effect op emitted in place with `emit_op`'s bytes (the yield resume's
`Load` on `module_info/1`, kind 1). -/
def inlineStep (ops : List mach.MachOp) (st : EncStep) : Bool :=
  match stepOps ops st with
  | [op] => effectOpB op && decide (1 ≤ st.count.val)
  | _ => false

theorem a64_stepEncoded_inline {code : List Std.U8} {lpc : Nat → Nat} {ops : List mach.MachOp}
    {addr : Nat} {st : EncStep} (hk : st.kind.val ≠ 0) (hb : inlineStep ops st = true)
    (hf : ∀ op ∈ ops, EffectOp op → EncodedA64 op)
    (he : ∀ op, stepOps ops st = [op] → A64EmitsAt code addr op) :
    StepEncoded (a64BlockAt code) (a64GroupRunP code lpc) ops addr st := by
  unfold inlineStep at hb
  split at hb
  · next op hops =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have hE : EffectOp op := effectOp_of_B' hb.1
      obtain ⟨ws, hcode, blk⟩ := a64BlockAt_of_emits (straight_of_effectOp hE)
        (hf op (mem_of_stepOps (by rw [hops]; simp)) hE) (he op hops)
      unfold StepEncoded
      simp only [hk, ↓reduceIte]
      have hB : [op].all effectOpB = true := by simpa using hb.1
      refine ⟨1, hb.2, by rw [hops]; simp, by rw [hops]; exact prefixOk_of_all hB, {},
        by simp [dropOk], ?_⟩
      rw [hops]
      refine a64GroupRunP_of (tailPc := addr + 4 * ws.length) hB fun s m hpc hrel hpre => ?_
      obtain ⟨s', r, pc', rel'⟩ := blk code addr s m hcode hpc hrel hpre.1
      exact ⟨s', r, pc', .inl (by rw [groupEff_none]; simpa [effOps] using rel')⟩
  · exact absurd hb (by simp)

/-! ### The `stp` pair of `module_info/1` (two `Store`s off `x28`) -/

theorem decode_stpX1X0X28 : decodeA64 0xA9068381#32 = some (.pair false 2 1 0 28 13#7) := by
  decide

/-- The memory after `stp x1, x0, [x28, #104]`. -/
def stpMem (s : A64St) : Memory :=
  (s.mem.write64 (s.x 28 + 104#64) (s.x 1)).write64 (s.x 28 + 104#64 + 8) (s.x 0)

/-- `stp x1, x0, [x28, #104]` implements `Store x1 [x28 + 104]; Store x0 [x28 + 112]`. -/
theorem a64_stpX1X0_block :
    BlockA64 [0xA9068381#32]
      (effOps [.Store 1#u8 28#u8 104#i32, .Store 0#u8 28#u8 112#i32])
      (PreOps [.Store 1#u8 28#u8 104#i32, .Store 0#u8 28#u8 112#i32]) := by
  intro code p s m hc hpc hrel _
  refine ⟨_, star_one (a64_step (codeAt_head (hpc ▸ hc)) decode_stpX1X0X28
    (ExecA64.pair (by decide) (by simp) (by decide))), ?_, ?_⟩
  · simp [A64St.pairExec, A64St.adv, hpc]
  · have hoff : (13#7 : BitVec 7).signExtend 64 <<< 3 = 104#64 := by decide
    have hst : s.pairExec false 2 1 0 28 13#7 =
        { s with pc := s.pc + 4, mem := stpMem s } := by
      simp only [A64St.pairExec, A64St.rsp, A64St.rz, A64St.adv, hoff, ite_true, ite_false,
        Bool.false_eq_true, show (2 : BitVec 2) ≠ 1 by decide, show (28 : Reg) ≠ 31 by decide,
        show (1 : Reg) ≠ 31 by decide, show (0 : Reg) ≠ 31 by decide] <;> rfl
    have e1 : s.x 1 = m.regs (1#u8 : Std.U8).val := hrel.tracked 1 (.inl (by unfold A64Reg; decide))
    have e0 : s.x 0 = m.regs (0#u8 : Std.U8).val := hrel.tracked 0 (.inl (by unfold A64Reg; decide))
    have e28 : s.x 28 = m.regs (28#u8 : Std.U8).val :=
      hrel.tracked 28 (.inl (by unfold A64Reg; decide))
    have o1 : BitVec.signExtend 64 (I32.bv 104#i32) = 104#64 := by decide
    have o2 : BitVec.signExtend 64 (I32.bv 112#i32) = 112#64 := by decide
    rw [hst]
    refine { hrel with mem := ?_ }
    simp only [effOps, effOp, MState.store64, MState.addr, stpMem]
    rw [hrel.mem, e1, e0, e28, o1, o2, BitVec.add_assoc,
      show (104#64 : BitVec 64) + 8 = 112#64 by decide]

/-- The `stp` step: `Store x1 [x28 + 104]; Store x0 [x28 + 112]`. -/
def stpStep (ops : List mach.MachOp) (st : EncStep) : Bool :=
  match stepOps ops st with
  | [.Store a b o1, .Store c d o2] =>
      a.val == 1 && b.val == 28 && o1.val == 104 && c.val == 0 && d.val == 28 && o2.val == 112 &&
        decide (2 ≤ st.count.val)
  | _ => false

theorem a64_stepEncoded_stp {code : List Std.U8} {lpc : Nat → Nat} {ops : List mach.MachOp}
    {addr : Nat} {st : EncStep} (hk : st.kind.val ≠ 0) (hb : stpStep ops st = true)
    (hc : CodeAt code addr [0xA9068381#32]) :
    StepEncoded (a64BlockAt code) (a64GroupRunP code lpc) ops addr st := by
  unfold stpStep at hb
  split at hb
  · next a b o1 c d o2 hops =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
      obtain ⟨⟨⟨⟨⟨⟨ha, hb'⟩, ho1⟩, hc'⟩, hd⟩, ho2⟩, hcnt⟩ := hb
      have e : [mach.MachOp.Store a b o1, .Store c d o2] =
          [.Store 1#u8 28#u8 104#i32, .Store 0#u8 28#u8 112#i32] := by
        have h1 : a = 1#u8 := UScalar.eq_of_val_eq (ha.trans rfl)
        have h2 : b = 28#u8 := UScalar.eq_of_val_eq (hb'.trans rfl)
        have h3 : o1 = 104#i32 := IScalar.eq_of_val_eq (ho1.trans rfl)
        have h4 : c = 0#u8 := UScalar.eq_of_val_eq (hc'.trans rfl)
        have h5 : d = 28#u8 := UScalar.eq_of_val_eq (hd.trans rfl)
        have h6 : o2 = 112#i32 := IScalar.eq_of_val_eq (ho2.trans rfl)
        subst h1 h2 h3 h4 h5 h6; rfl
      rw [e] at hops
      unfold StepEncoded
      simp only [hk, ↓reduceIte]
      refine ⟨2, hcnt, by rw [hops]; simp, by rw [hops]; rfl, {}, by simp [dropOk], ?_⟩
      rw [hops]
      refine a64GroupRunP_of (tailPc := addr + 4) rfl fun s m hpc hrel hpre => ?_
      obtain ⟨s', r, pc', rel'⟩ := a64_stpX1X0_block code addr s m hc hpc hrel hpre
      exact ⟨s', r, pc', .inl (by rw [groupEff_none]; exact rel')⟩
  · exact absurd hb (by simp)

/-- Every AArch64 step of F0 falls in one of the classes above. -/
theorem f0_a64_step_classes : ∀ i, i < 3 →
    (fnSteps stepsF0A64 i).all (fun st => st.kind.val == 0 ||
      noEffectStep (fnOps stF0A64.mach i) st || cbzStep (fnOps stF0A64.mach i) st ||
      retSiteStep (fnOps stF0A64.mach i) st || inlineStep (fnOps stF0A64.mach i) st ||
      linkSiteStep (fnOps stF0A64.mach i) st || stpStep (fnOps stF0A64.mach i) st) = true := by
  intro i hi
  interval_cases i <;> decide +kernel

/-- The `Return` site part of `f0_a64_stepEncoded`. -/
theorem f0_a64_retSite (code : List Std.U8) (lpc : Nat → Nat) (i : Nat) (addr : EncStep → Nat)
    (st : EncStep)
    (hk : st.kind.val ≠ 0) (hr : retSiteStep (fnOps stF0A64.mach i) st = true)
    (hsite : retSiteStep (fnOps stF0A64.mach i) st = true → ∀ op,
        (stepOps (fnOps stF0A64.mach i) st).head? = some op →
        ∃ w imm stub, CodeAt code (addr st) [w] ∧ decodeA64 w = some (.branch false imm) ∧
          brTarget (addr st) imm.toInt = some stub ∧ A64EmitsAt code stub op) :
      StepEncoded (a64BlockAt code) (a64GroupRunP code lpc) (fnOps stF0A64.mach i) (addr st) st := by
  refine stepEncoded_retSite hk hr fun op hop => ?_
  obtain ⟨w, imm, stub, hc, hd, ht, hem⟩ := hsite hr op hop
  have hmem : op ∈ fnOps stF0A64.mach i :=
    mem_of_stepOps (List.mem_of_mem_head? hop)
  have hE : EffectOp op := by
    unfold retSiteStep at hr
    split at hr
    · next d imm fs hops => rw [hops] at hop; cases hop; trivial
    · exact absurd hr (by simp)
  have ⟨f, hf, hm⟩ := fnOps_mem hmem
  obtain ⟨tp, g⟩ := a64_branchStub_groupRun hc hd ht (straight_of_effectOp hE)
    (F0EncodeWitness.f0_stF0A64_encodedA64 f hf op hm hE) hem
  exact a64GroupRunP_of (by simpa using effectOpB_of hE) (groupRun_mono g fun _ _ h => .inl h)

/-- **F0, AArch64: every step** meets `StepEncoded`, given the byte facts `verify_encoded` checks
at the step's address (kind 0: `emit_op`'s bytes; sites: the branch word and the stub's bytes;
the `stp` pair: its word). -/
theorem f0_a64_stepEncoded (code : List Std.U8) (lpc : Nat → Nat) (i : Nat) (addr : EncStep → Nat)
    (hi : i < 3) :
    ∀ st ∈ fnSteps stepsF0A64 i,
      (∀ op, stepOps (fnOps stF0A64.mach i) st = [op] → EffectOp op → A64EmitsAt code (addr st) op) →
      (cbzStep (fnOps stF0A64.mach i) st = true → ∀ a imm c l,
        stepOps (fnOps stF0A64.mach i) st = [.CmpRI a imm, .Jcc c l] → ∃ w rt imm19,
          CodeAt code (addr st) [w] ∧ decodeA64 w = some (.cbz (cbzNz c) rt imm19) ∧
          brTarget (addr st) imm19.toInt = some (lpc l.val) ∧ rt.toNat = a.val) →
      (retSiteStep (fnOps stF0A64.mach i) st = true → ∀ op,
        (stepOps (fnOps stF0A64.mach i) st).head? = some op →
        ∃ w imm stub, CodeAt code (addr st) [w] ∧ decodeA64 w = some (.branch false imm) ∧
          brTarget (addr st) imm.toInt = some stub ∧ A64EmitsAt code stub op) →
      (linkSiteStep (fnOps stF0A64.mach i) st = true → ∀ pre,
        sitePre (stepOps (fnOps stF0A64.mach i) st) = some pre →
        ∃ w imm stub q, CodeAt code (addr st) [w] ∧ decodeA64 w = some (.branch true imm) ∧
          brTarget (addr st) imm.toInt = some stub ∧ A64EmitsSeq code stub pre q) →
      (stpStep (fnOps stF0A64.mach i) st = true → CodeAt code (addr st) [0xA9068381#32]) →
      StepEncoded (a64BlockAt code) (a64GroupRunP code lpc) (fnOps stF0A64.mach i) (addr st) st := by
  intro st hst he hcbz hsite hlink hstpc
  have hcl := List.all_eq_true.1 (f0_a64_step_classes i hi) st hst
  simp only [Bool.or_eq_true, beq_iff_eq] at hcl
  by_cases hk : st.kind.val = 0
  · exact f0_a64_stepEncoded_kind0 code i addr _ hi st hst hk he
  · rcases hcl with (((((h0 | hn) | hc) | hr) | hin) | hl) | hstp
    · exact absurd h0 hk
    · exact a64_stepEncoded_noEffect hk hn
    · exact a64_stepEncoded_cbz hk hc (hcbz hc)
    · exact f0_a64_retSite code lpc i addr st hk hr hsite
    · exact a64_stepEncoded_inline hk hin (fun op hop hE =>
        have ⟨f, hf, hm⟩ := fnOps_mem hop
        F0EncodeWitness.f0_stF0A64_encodedA64 f hf op hm hE)
        (fun op hops => he op hops ((by
          unfold inlineStep at hin; rw [hops] at hin
          simp only [Bool.and_eq_true] at hin
          exact effectOp_of_B' hin.1)))
    · refine a64_stepEncoded_linkSite hk hl fun pre hpre => ?_
      obtain ⟨w, imm, stub, q, hc, hd, ht, hem⟩ := hlink hl pre hpre
      refine ⟨w, imm, stub, q, hc, hd, ht, a64Seq_of_emits pre stub q (fun op hop => ?_) hem⟩
      have hb := hl
      unfold linkSiteStep at hb
      rw [hpre] at hb
      simp only [Bool.and_eq_true, List.all_eq_true] at hb
      have hE : EffectOp op := effectOp_of_B' (hb.1 op hop).1
      have hmem : op ∈ fnOps stF0A64.mach i := by
        obtain ⟨_, htake, _⟩ := sitePre_spec hpre
        exact mem_of_stepOps (List.mem_of_mem_take (by rw [htake]; exact hop))
      have ⟨f, hf, hm⟩ := fnOps_mem hmem
      exact ⟨straight_of_effectOp hE, F0EncodeWitness.f0_stF0A64_encodedA64 f hf op hm hE⟩
    · exact a64_stepEncoded_stp hk hstp (hstpc hstp)

/-! ## x86-64 groups: frame / control steps and the `test` sites -/

/-- `test rax, rax` implements `CmpRI r0, 0` (the setup site's form of the compare; same flags). -/
theorem x86_testRax_block {a : Std.U8} {imm : Std.I32} (ha : a.val = 0) (hi : imm.bv = 0) :
    BlockX86 F0SiteWitness.testRaxBytes (effOp (.CmpRI a imm)) := by
  intro code s m hf hm _
  refine ⟨_, F0SiteWitness.f0_x86_cmp_site hf, rfl, ?_⟩
  refine ⟨hm.tracked, ?_, hm.mem, by simp [effOp, effCmp, MState.setFlags],
    by simp [effOp, effCmp, MState.setFlags]⟩
  intro u v hv
  simp only [effOp, effCmp, MState.setFlags, Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl⟩ := hv
  rw [hi, ha]
  simp [X86St.adv, hm.regs 0 (by decide)]

/-- A `CmpRI r0, 0` step emitted by the setup site as `test rax, rax` (kind 1). -/
def testStep (ops : List mach.MachOp) (st : EncStep) : Bool :=
  match stepOps ops st with
  | [.CmpRI a imm] => a.val == 0 && imm.bv == 0 && decide (1 ≤ st.count.val)
  | _ => false

theorem x86_stepEncoded_test {code : List Std.U8} {lpc : Nat → Nat} {ops : List mach.MachOp}
    {addr : Nat} {st : EncStep} (hk : st.kind.val ≠ 0) (hb : testStep ops st = true)
    (hbytes : X86BytesAt code addr F0SiteWitness.testRaxBytes) :
    StepEncoded (x86BlockAt code) (x86GroupRunP code lpc) ops addr st := by
  unfold testStep at hb
  split at hb
  · next a imm hops =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
      obtain ⟨⟨ha, hi⟩, hc⟩ := hb
      unfold StepEncoded
      simp only [hk, ↓reduceIte]
      refine ⟨1, hc, ?_, by rw [hops]; rfl, {}, by simp [dropOk], ?_⟩
      · rw [hops]; simp
      · rw [hops]
        refine x86GroupRunP_of (tailPc := addr + 3) rfl fun s m hpc hrel _ => ?_
        have hpc' : s.pc = addr := hpc
        obtain ⟨s', run, pc', rel'⟩ :=
          x86_testRax_block ha hi code s m (by rw [hpc']; exact hbytes) hrel trivial
        refine ⟨s', run, ?_, ?_⟩
        · show s'.pc = addr + 3
          rw [pc', hpc']; rfl
        · left
          rw [groupEff_none]
          simpa [effOps] using rel'
  · exact absurd hb (by simp)

theorem x86_stepEncoded_noEffect {code : List Std.U8} {lpc : Nat → Nat} {ops : List mach.MachOp}
    {addr : Nat} {st : EncStep} (hk : st.kind.val ≠ 0) (hn : noEffectStep ops st = true) :
    StepEncoded (x86BlockAt code) (x86GroupRunP code lpc) ops addr st :=
  stepEncoded_noEffect hk hn
    (x86GroupRunP_of rfl (groupRun_mono (groupRun_nil _ _ _ _) fun _ _ h => .inl h))

/-! ### `call` sites to a stub (`CallImm`, `Yield`) -/

theorem regsRel_push {m : MState} {s u : X86St} (h : RegsRelX86 m s) (ra : BitVec 64)
    (ur : u.r = Function.update s.r 4 (s.r 4 - 8)) (um : u.mem = s.mem.write64 (s.r 4 - 8) ra)
    (uf : u.flags = s.flags) : RegsRelX86 (pushM m ra) u := by
  have h4 : s.r 4 = m.regs 4 := h.regs 4 (by decide)
  refine ⟨fun r hr => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h4' : r = 4
    · subst h4'; simp [pushM, ur, h4]
    · simp [pushM, ur, Function.update_of_ne h4', h.tracked r hr]
  · intro a b hab; rw [uf]; exact h.cmp a b hab
  · rw [um, h4, h.mem]; rfl
  · intro ov hov; rw [uf]; exact h.overflow ov hov
  · intro src hs; rw [uf]; exact h.xflags src hs

/-- Ops that neither read nor write RSP nor memory: their effect commutes with a push. -/
def noRsp : mach.MachOp → Bool
  | .MovRI d _ => d.val != 4
  | .MovRR d s => d.val != 4 && s.val != 4
  | _ => false

theorem effOp_push {op : mach.MachOp} (h : noRsp op = true) (m : MState) (ra : BitVec 64) :
    effOp op (pushM m ra) = pushM (effOp op m) ra ∧ (EffPre op m → EffPre op (pushM m ra)) := by
  cases op <;> simp only [noRsp, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.false_eq_true] at h <;>
    refine ⟨?_, fun _ => by simp [EffPre]⟩
  · rename_i d s
    simp only [effOp, MState.set, pushM]
    rw [Function.update_of_ne h.2, Function.update_of_ne (Ne.symm h.1)]
    congr 1
    exact Function.update_comm (Ne.symm h.1) _ _ _
  · rename_i d imm
    simp only [effOp, MState.set, pushM]
    rw [Function.update_of_ne (Ne.symm h)]
    congr 1
    exact Function.update_comm (Ne.symm h) _ _ _

/-- A `call` site to a stub that starts with `emit_op`'s bytes for `op`: the run ends `x86Pushed`
to `op`'s effect. -/
theorem x86_callStub_groupRun {code : List Std.U8} {addr stub : Nat} {d : BitVec 32}
    {op : mach.MachOp} (hc : X86BytesAt code addr (call32Bytes d))
    (ht : x86Target addr 5 d = some stub) (hs : Straight op) (hf : EncodedX86 op)
    (hx : noRsp op = true) (he : X86EmitsAt code stub op) :
    ∃ tailPc, GroupRun (x86LTS code) (·.pc) RegsRelX86 (x86Pushed (addr + 5)) addr
      (groupEff [op] {}) (PreOps [op]) tailPc := by
  obtain ⟨bs, hcode, blk⟩ := x86BlockAt_of_emits hs hf he
  refine ⟨stub + bs.length, fun s m hpc hrel hpre => ?_⟩
  have hpc' : s.pc = addr := hpc
  obtain ⟨u, h1, upc, ur, um, uf⟩ :=
    x86_callFunc_run code s d stub (by rw [hpc']; exact hc) (by rw [hpc']; exact ht)
  set ra := BitVec.ofNat 64 (s.pc + 5)
  have hra : BitVec.ofNat 64 (addr + 5) = ra := by rw [← hpc']
  obtain ⟨e, pp⟩ := effOp_push hx m ra
  obtain ⟨s', r2, pc2, rel2⟩ := blk code u (pushM m ra) (by rw [upc]; exact hcode)
    (regsRel_push hrel ra ur um uf) (pp hpre.1)
  refine ⟨s', star_trans0 h1 r2, by show s'.pc = _; rw [pc2, upc], ?_⟩
  unfold x86Pushed
  rw [hra, groupEff_none]
  simpa [effOps, e] using rel2

/-- An x86-64 `call` site step: one effect op that leaves RSP and memory alone, then the call. -/
def callSiteStep (ops : List mach.MachOp) (st : EncStep) : Bool :=
  match sitePre (stepOps ops st) with
  | some [op] => effectOpB op && noRsp op && decide (1 ≤ st.count.val)
  | _ => false

theorem x86_stepEncoded_callSite {code : List Std.U8} {lpc : Nat → Nat} {ops : List mach.MachOp}
    {addr : Nat} {st : EncStep} (hk : st.kind.val ≠ 0) (hb : callSiteStep ops st = true)
    (hrun : ∀ op, sitePre (stepOps ops st) = some [op] → ∃ tailPc,
      GroupRun (x86LTS code) (·.pc) RegsRelX86 (x86Pushed (addr + 5)) addr (groupEff [op] {})
        (PreOps [op]) tailPc) :
    StepEncoded (x86BlockAt code) (x86GroupRunP code lpc) ops addr st := by
  unfold callSiteStep at hb
  split at hb
  · next op hpre =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨_, htake, htail, hcall⟩ := sitePre_spec hpre
      have hB : [op].all effectOpB = true := by simpa using hb.1.1
      unfold StepEncoded
      simp only [hk, ↓reduceIte]
      have htake' : (stepOps ops st).take 1 = [op] := htake
      refine ⟨1, hb.2, htail, by rw [htake']; exact prefixOk_of_all hB, {}, by simp [dropOk], ?_⟩
      rw [htake']
      obtain ⟨tp, g⟩ := hrun op hpre
      exact x86GroupRunP_of hB (groupRun_mono g fun _ _ h => .inr ⟨hcall, h⟩)
  · exact absurd hb (by simp)

/-! ### The `Yield` site after a `Store` (x86 `module_info/1`): the stub stores at `[rsp + 8]` -/

theorem write64_congr_at {m1 m2 : Memory} {x : BitVec 64} (h : m1 x = m2 x) (b w : BitVec 64) :
    (m1.write64 b w) x = (m2.write64 b w) x := by
  unfold Memory.write64
  generalize List.range 8 = l
  induction l generalizing m1 m2 with
  | nil => exact h
  | cons i rest ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases hx : x = b + BitVec.ofNat 64 i
    · subst hx; simp
    · simp [Function.update_of_ne hx, h]

/-- Writes to two 8-byte words far apart commute. -/
theorem write64_comm_far (m : Memory) (a b va vb : BitVec 64) (h : Far a b) :
    (m.write64 a va).write64 b vb = (m.write64 b vb).write64 a va := by
  funext x
  by_cases ha : ∃ i < 8, x = a + BitVec.ofNat 64 i
  · obtain ⟨i, hi, rfl⟩ := ha
    have hb : ∀ j < 8, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j :=
      fun j hj => far_byte a b h i j hi hj
    rw [write64_byte_outside _ _ _ _ hb]
    exact write64_congr_at (write64_byte_outside _ _ _ _ hb).symm a va
  · push_neg at ha
    have ha' : ∀ i < 8, x ≠ a + BitVec.ofNat 64 i := ha
    rw [write64_byte_outside _ _ _ _ ha']
    exact write64_congr_at (write64_byte_outside _ _ _ _ ha') b vb

/-- `pushM` then `Store r [rsp + 8]` is `Store r [rsp]` then `pushM` (the store's word is the one
above the pushed return address). -/
theorem store_push (m : MState) (ra : BitVec 64) (r : Std.U8) (hr : r.val ≠ 4) :
    effOp (.Store r 4#u8 8#i32) (pushM m ra) = pushM (effOp (.Store r 4#u8 0#i32) m) ra := by
  have o8 : BitVec.signExtend 64 (I32.bv 8#i32) = 8#64 := by decide
  have o0 : BitVec.signExtend 64 (I32.bv 0#i32) = 0#64 := by decide
  simp only [effOp, MState.store64, MState.addr, pushM]
  have h4 : (4#u8 : Std.U8).val = 4 := rfl
  rw [h4, Function.update_self, Function.update_of_ne hr, o8, o0,
    show (8#64 : BitVec 64) = 8 from rfl, show (0#64 : BitVec 64) = 0 from rfl, sub_add_cancel,
    add_zero]
  congr 1
  refine (write64_comm_far _ _ _ _ _ ?_)
  unfold Far
  rw [sub_sub_cancel_left]
  decide

/-- The code at `p` holds x86-64 `emit_op`'s bytes for each of `ops` in turn, ending at `q`. -/
def X86EmitsSeq (code : List Std.U8) : Nat → List mach.MachOp → Nat → Prop
  | p, [], q => p = q
  | p, op :: ops, q => p ≤ code.length ∧ ∃ bs : List Std.U8,
      (∀ r, encode.x86_64.emit_op ⟨alloc.vec.Vec.new _⟩ x86OpsState0 (oneOp op) 0#usize 0#u32 =
        .ok r → r.2.1.buf.val = bs) ∧
      bs <+: code.drop p ∧ X86EmitsSeq code (p + bs.length) ops q

theorem x86Seq_run {code : List Std.U8} :
    ∀ (ops : List mach.MachOp) (p q : Nat), (∀ op ∈ ops, Straight op ∧ EncodedX86 op) →
      X86EmitsSeq code p ops q → ∀ (s : X86St) (m : MState), s.pc = p → RegsRelX86 m s →
      PreOps ops m →
      ∃ s', Star (x86LTS code) s [] s' ∧ s'.pc = q ∧ RegsRelX86 (effOps ops m) s'
  | [], p, q, _, h, s, m, hpc, hrel, _ =>
      ⟨s, Spec.Mach.Star.refl (L := x86LTS code) (s := s), hpc.trans h, hrel⟩
  | op :: ops, p, q, hops, ⟨hl, bs, hbs, hp, rest⟩, s, m, hpc, hrel, ⟨hpre, hpres⟩ => by
      have ⟨hs, hf⟩ := hops op (List.mem_cons_self ..)
      obtain ⟨e', bs', run, buf, blk⟩ := x86_emit_op_block ⟨alloc.vec.Vec.new _⟩ x86OpsState0
        (oneOp op) 0#usize 0#u32 op (oneOp_get op) hs hf (by simp [alloc.vec.Vec.new]; scalar_tac)
      have hb : bs = bs' := by rw [← hbs _ run]; simpa [alloc.vec.Vec.new] using buf
      subst hb
      obtain ⟨s1, r1, pc1, rel1⟩ := blk code s m (by rw [hpc]; exact x86BytesAt_of_prefix hp hl)
        hrel hpre
      obtain ⟨s2, r2, pc2, rel2⟩ := x86Seq_run ops _ q
        (fun o ho => hops o (List.mem_cons_of_mem _ ho)) rest s1 (effOp op m)
        (by rw [pc1, hpc]) rel1 hpres
      exact ⟨s2, star_trans0 r1 r2, pc2, rel2⟩

/-- The x86-64 `Yield` site after a `Store` of `rax` to `[rsp]`: `call stub`, the stub stores at
`[rsp + 8]` (above the pushed return address) and moves `r15` to `rdi`; the run ends `x86Pushed`
to the prefix `Store` + `MovRR`. -/
theorem x86_storeYieldStub_groupRun {code : List Std.U8} {addr stub q : Nat} {d : BitVec 32}
    (hc : X86BytesAt code addr (call32Bytes d)) (ht : x86Target addr 5 d = some stub)
    (hseq : X86EmitsSeq code stub [.Store 0#u8 4#u8 8#i32, .MovRR 7#u8 15#u8] q) :
    GroupRun (x86LTS code) (·.pc) RegsRelX86 (x86Pushed (addr + 5)) addr
      (groupEff [.Store 0#u8 4#u8 0#i32, .MovRR 7#u8 15#u8] {})
      (PreOps [.Store 0#u8 4#u8 0#i32, .MovRR 7#u8 15#u8]) q := by
  intro s m hpc hrel _
  have hpc' : s.pc = addr := hpc
  obtain ⟨u, h1, upc, ur, um, uf⟩ :=
    x86_callFunc_run code s d stub (by rw [hpc']; exact hc) (by rw [hpc']; exact ht)
  set ra := BitVec.ofNat 64 (s.pc + 5)
  have hra : BitVec.ofNat 64 (addr + 5) = ra := by rw [← hpc']
  have hops : ∀ op ∈ [mach.MachOp.Store 0#u8 4#u8 8#i32, .MovRR 7#u8 15#u8],
      Straight op ∧ EncodedX86 op := by
    intro op hop
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
    rcases hop with rfl | rfl <;> exact ⟨trivial, by simp [EncodedX86, X86Tracked]⟩
  obtain ⟨s', r2, pc2, rel2⟩ := x86Seq_run _ stub q hops hseq u (pushM m ra) upc
    (regsRel_push hrel ra ur um uf) (by simp [PreOps, EffPre])
  refine ⟨s', star_trans0 h1 r2, pc2, ?_⟩
  unfold x86Pushed
  rw [hra, groupEff_none]
  have e1 := store_push m ra 0#u8 (by decide)
  have e2 := (effOp_push (op := .MovRR 7#u8 15#u8) (by decide) (effOp (.Store 0#u8 4#u8 0#i32) m)
    ra).1
  simp only [effOps] at rel2 ⊢
  rw [e1, e2] at rel2
  exact rel2

/-- The x86-64 step `[Store rax [rsp], MovRR rdi r15, CallRt _]` (`module_info/1`'s yield). -/
def storeYieldStep (ops : List mach.MachOp) (st : EncStep) : Bool :=
  match stepOps ops st with
  | [.Store a b o, .MovRR dd ss, .CallRt _ _] =>
      a.val == 0 && b.val == 4 && o.val == 0 && dd.val == 7 && ss.val == 15 &&
        decide (2 ≤ st.count.val)
  | _ => false

theorem x86_stepEncoded_storeYield {code : List Std.U8} {lpc : Nat → Nat}
    {ops : List mach.MachOp} {addr : Nat} {st : EncStep} (hk : st.kind.val ≠ 0)
    (hb : storeYieldStep ops st = true)
    (hrun : ∃ d stub q, X86BytesAt code addr (call32Bytes d) ∧ x86Target addr 5 d = some stub ∧
      X86EmitsSeq code stub [.Store 0#u8 4#u8 8#i32, .MovRR 7#u8 15#u8] q) :
    StepEncoded (x86BlockAt code) (x86GroupRunP code lpc) ops addr st := by
  unfold storeYieldStep at hb
  split at hb
  · next a b o dd ss sym sp hops =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
      obtain ⟨⟨⟨⟨⟨ha, hb'⟩, ho⟩, hd⟩, hs⟩, hcnt⟩ := hb
      have e : [mach.MachOp.Store a b o, .MovRR dd ss] =
          [.Store 0#u8 4#u8 0#i32, .MovRR 7#u8 15#u8] := by
        have h1 : a = 0#u8 := UScalar.eq_of_val_eq (ha.trans rfl)
        have h2 : b = 4#u8 := UScalar.eq_of_val_eq (hb'.trans rfl)
        have h3 : o = 0#i32 := IScalar.eq_of_val_eq (ho.trans rfl)
        have h4 : dd = 7#u8 := UScalar.eq_of_val_eq (hd.trans rfl)
        have h5 : ss = 15#u8 := UScalar.eq_of_val_eq (hs.trans rfl)
        subst h1 h2 h3 h4 h5; rfl
      unfold StepEncoded
      simp only [hk, ↓reduceIte]
      have ht2 : List.take 2 [mach.MachOp.Store a b o, .MovRR dd ss, .CallRt sym sp] =
          [.Store 0#u8 4#u8 0#i32, .MovRR 7#u8 15#u8] := by rw [← e]; rfl
      refine ⟨2, hcnt, by rw [hops]; simp [EffectOp], by rw [hops, ht2]; rfl, {},
        by simp [dropOk], ?_⟩
      rw [hops, ht2]
      obtain ⟨d, stub, q, hc, htg, hseq⟩ := hrun
      exact x86GroupRunP_of rfl (groupRun_mono (x86_storeYieldStub_groupRun hc htg hseq)
        fun _ _ h => .inr ⟨rfl, h⟩)
  · exact absurd hb (by simp)

/-- Every x86-64 step of F0 falls in one of the classes above. -/
theorem f0_x86_step_classes : ∀ i, i < 3 →
    (fnSteps stepsF0 i).all (fun st => st.kind.val == 0 ||
      noEffectStep (fnOps stF0.mach i) st || testStep (fnOps stF0.mach i) st ||
      retSiteStep (fnOps stF0.mach i) st || callSiteStep (fnOps stF0.mach i) st ||
      storeYieldStep (fnOps stF0.mach i) st) = true := by
  intro i hi
  interval_cases i <;> decide +kernel

/-- The `Return` site part of `f0_x86_stepEncoded`. -/
theorem f0_x86_retSite (code : List Std.U8) (lpc : Nat → Nat) (i : Nat) (addr : EncStep → Nat)
    (st : EncStep)
    (hk : st.kind.val ≠ 0) (hr : retSiteStep (fnOps stF0.mach i) st = true)
    (hsite : retSiteStep (fnOps stF0.mach i) st = true → ∀ op,
        (stepOps (fnOps stF0.mach i) st).head? = some op →
        ∃ d stub, X86BytesAt code (addr st) (jmp32Bytes d) ∧ x86Target (addr st) 5 d = some stub ∧
          X86EmitsAt code stub op) :
    StepEncoded (x86BlockAt code) (x86GroupRunP code lpc) (fnOps stF0.mach i) (addr st) st := by
  refine stepEncoded_retSite hk hr fun op hop => ?_
  obtain ⟨d, stub, hc, htg, hem⟩ := hsite hr op hop
  have hmem : op ∈ fnOps stF0.mach i :=
    mem_of_stepOps (List.mem_of_mem_head? hop)
  have hE : EffectOp op := by
    unfold retSiteStep at hr
    split at hr
    · next d imm fs hops => rw [hops] at hop; cases hop; trivial
    · exact absurd hr (by simp)
  have ⟨f, hf, hm⟩ := fnOps_mem hmem
  obtain ⟨tp, g⟩ := x86_jmpStub_groupRun hc htg (straight_of_effectOp hE)
    (F0EncodeWitness.f0_stF0_encodedX86 f hf op hm hE) hem
  exact x86GroupRunP_of (by simpa using effectOpB_of hE) (groupRun_mono g fun _ _ h => .inl h)

/-- **F0, x86-64: every step** meets `StepEncoded`, given the byte facts `verify_encoded` checks
at the step's address (kind 0: `emit_op`'s bytes; the `test` sites: `test rax, rax`; sites: the
`call` / `jmp` and the stub's bytes). -/
theorem f0_x86_stepEncoded (code : List Std.U8) (lpc : Nat → Nat) (i : Nat) (addr : EncStep → Nat)
    (hi : i < 3) :
    ∀ st ∈ fnSteps stepsF0 i,
      (∀ op, stepOps (fnOps stF0.mach i) st = [op] → EffectOp op → X86EmitsAt code (addr st) op) →
      (testStep (fnOps stF0.mach i) st = true → X86BytesAt code (addr st) F0SiteWitness.testRaxBytes) →
      (retSiteStep (fnOps stF0.mach i) st = true → ∀ op,
        (stepOps (fnOps stF0.mach i) st).head? = some op →
        ∃ d stub, X86BytesAt code (addr st) (jmp32Bytes d) ∧ x86Target (addr st) 5 d = some stub ∧
          X86EmitsAt code stub op) →
      (callSiteStep (fnOps stF0.mach i) st = true → ∀ op,
        sitePre (stepOps (fnOps stF0.mach i) st) = some [op] →
        ∃ d stub, X86BytesAt code (addr st) (call32Bytes d) ∧ x86Target (addr st) 5 d = some stub ∧
          X86EmitsAt code stub op) →
      (storeYieldStep (fnOps stF0.mach i) st = true → ∃ d stub q,
        X86BytesAt code (addr st) (call32Bytes d) ∧ x86Target (addr st) 5 d = some stub ∧
        X86EmitsSeq code stub [.Store 0#u8 4#u8 8#i32, .MovRR 7#u8 15#u8] q) →
      StepEncoded (x86BlockAt code) (x86GroupRunP code lpc) (fnOps stF0.mach i) (addr st) st := by
  intro st hst he ht hsite hcall hsy
  have hcl := List.all_eq_true.1 (f0_x86_step_classes i hi) st hst
  simp only [Bool.or_eq_true, beq_iff_eq] at hcl
  by_cases hk : st.kind.val = 0
  · exact f0_x86_stepEncoded_kind0 code i addr _ hi st hst hk he
  · rcases hcl with ((((h0 | hn) | hc) | hr) | hcs) | hsyv
    · exact absurd h0 hk
    · exact x86_stepEncoded_noEffect hk hn
    · exact x86_stepEncoded_test hk hc (ht hc)
    · exact f0_x86_retSite code lpc i addr st hk hr hsite
    · refine x86_stepEncoded_callSite hk hcs fun op hpre => ?_
      obtain ⟨d, stub, hc, htg, hem⟩ := hcall hcs op hpre
      have hb := hcs
      unfold callSiteStep at hb
      rw [hpre] at hb
      simp only [Bool.and_eq_true] at hb
      have hE : EffectOp op := effectOp_of_B' hb.1.1
      have hmem : op ∈ fnOps stF0.mach i := by
        obtain ⟨_, htake, _⟩ := sitePre_spec hpre
        exact mem_of_stepOps (List.mem_of_mem_take (by rw [htake]; simp))
      have ⟨f, hf, hm⟩ := fnOps_mem hmem
      exact x86_callStub_groupRun hc htg (straight_of_effectOp hE)
        (F0EncodeWitness.f0_stF0_encodedX86 f hf op hm hE) hb.1.2 hem
    · exact x86_stepEncoded_storeYield hk hsyv (hsy hsyv)

end BeamcProofs.Sim.StepEncodedF0

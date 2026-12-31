/-
`StepEncoded` for kind-0 steps (`STEP_OP`, one op through `emit_op`).

The per-op block lemmas (`x86_emit_op_block`, `a64_emit_op_block`) say the bytes `emit_op` appends
implement the op. `X86EmitsAt` / `A64EmitsAt` say the code at an address starts with the bytes
`emit_op` writes for the op alone (the one-op slice `[op]`, an empty emitter): the per-step byte
fact `verify_encoded` checks when it re-emits a kind-0 step (V1.9; plan r3: the steps and their
addresses are the validator's output, `ENCODE-WITNESS-BIND`). From it, a kind-0 step meets
`StepEncoded` for every effect op whose straight-op side conditions hold (`EncodedX86` /
`EncodedA64`).

The extracted `emit_op` does not reduce in the kernel (Aeneas' `Result`), so the byte fact is a
premise here rather than decided on the F0 text; `emit_op`'s straight arms read neither the
emitter's earlier bytes nor the label / fixup state, which is why a re-emission from an empty
emitter is the check.
-/
import BeamcProofs.Sim.MachToIsa.StepEncoded
import BeamcProofs.Sim.MachToIsa.A64EmitOp
import BeamcProofs.Sim.MachToIsa.X86EmitOp

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top

/-- The one-op slice `[op]`. -/
def oneOp (op : mach.MachOp) : Slice mach.MachOp := Slice.from [op] (by scalar_tac)

theorem oneOp_get (op : mach.MachOp) : (oneOp op).val[(0#usize : Std.Usize).val]? = some op :=
  rfl

/-- An empty AArch64 op-emitter state. -/
def a64OpsState0 : encode.aarch64.OpsState :=
  ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
   alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, 0#u8, false⟩

/-- An empty x86-64 op-emitter state. -/
def x86OpsState0 : encode.x86_64.OpsState :=
  ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
   alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, 0#u8, false⟩

/-- The code at `addr` starts with the bytes AArch64 `emit_op` writes for `op` alone from an empty
emitter: the per-step byte fact `verify_encoded` checks for a kind-0 step (V1.9, bound to the
image by `ENCODE-WITNESS-BIND`). -/
def A64EmitsAt (code : List Std.U8) (addr : Nat) (op : mach.MachOp) : Prop :=
  addr ≤ code.length ∧ ∀ r, encode.aarch64.emit_op ⟨alloc.vec.Vec.new _⟩ a64OpsState0 (oneOp op)
    0#usize 0#u32 = .ok r → r.2.1.buf.val <+: code.drop addr

/-- The same for x86-64 `emit_op`. -/
def X86EmitsAt (code : List Std.U8) (addr : Nat) (op : mach.MachOp) : Prop :=
  addr ≤ code.length ∧ ∀ r, encode.x86_64.emit_op ⟨alloc.vec.Vec.new _⟩ x86OpsState0 (oneOp op)
    0#usize 0#u32 = .ok r → r.2.1.buf.val <+: code.drop addr

theorem straight_of_effectOp {op : mach.MachOp} (h : EffectOp op) : Straight op := by
  cases op <;> simp_all [EffectOp, Straight]

theorem codeAt_of_prefix {code : List Std.U8} {addr : Nat} {ws : List (BitVec 32)}
    (h : (ws.map le32).flatten <+: code.drop addr) (hl : addr ≤ code.length) :
    CodeAt code addr ws := by
  obtain ⟨t, ht⟩ := h
  refine ⟨code.take addr, t, ?_, by simp [List.length_take]; omega⟩
  rw [List.append_assoc, ht, List.take_append_drop]

theorem x86BytesAt_of_prefix {code : List Std.U8} {addr : Nat} {bs : List Std.U8}
    (h : bs <+: code.drop addr) (hl : addr ≤ code.length) : X86BytesAt code addr bs := by
  obtain ⟨t, ht⟩ := h
  refine ⟨code.take addr, t, ?_, by simp [List.length_take]; omega⟩
  rw [List.append_assoc, ht, List.take_append_drop]

/-- The AArch64 block predicate of `ENCODE` (`Top.a64Block`). -/
def a64BlockAt (code : List Std.U8) (pc : Nat) (op : mach.MachOp) : Prop :=
  ∃ ws, CodeAt code pc ws ∧ BlockA64 ws (effOp op) (EffPre op)

/-- The x86-64 block predicate of `ENCODE` (`Top.x86Block`). -/
def x86BlockAt (code : List Std.U8) (pc : Nat) (op : mach.MachOp) : Prop :=
  ∃ bs, X86BytesAt code pc bs ∧ BlockX86 bs (effOp op) (EffPre op)

theorem a64BlockAt_of_emits {code : List Std.U8} {addr : Nat} {op : mach.MachOp}
    (hs : Straight op) (hf : EncodedA64 op) (he : A64EmitsAt code addr op) :
    a64BlockAt code addr op := by
  obtain ⟨e', ws, run, buf, blk⟩ := a64_emit_op_block ⟨alloc.vec.Vec.new _⟩ a64OpsState0
    (oneOp op) 0#usize 0#u32 op (oneOp_get op) hs hf
    (by
      intro d s next _ h
      have hn : (oneOp op).val[(0#usize : Std.Usize).val + 1]? = none := rfl
      rw [hn] at h
      exact absurd h (by simp))
    (by simp [alloc.vec.Vec.new]; scalar_tac)
  refine ⟨ws, codeAt_of_prefix ?_ he.1, blk⟩
  have hp := he.2 _ run
  simpa [buf, alloc.vec.Vec.new] using hp

theorem x86BlockAt_of_emits {code : List Std.U8} {addr : Nat} {op : mach.MachOp}
    (hs : Straight op) (hf : EncodedX86 op) (he : X86EmitsAt code addr op) :
    x86BlockAt code addr op := by
  obtain ⟨e', bs, run, buf, blk⟩ := x86_emit_op_block ⟨alloc.vec.Vec.new _⟩ x86OpsState0
    (oneOp op) 0#usize 0#u32 op (oneOp_get op) hs hf
    (by simp [alloc.vec.Vec.new]; scalar_tac)
  have hp := he.2 _ run
  have hbs : e'.buf.val = bs := by simpa [alloc.vec.Vec.new] using buf
  exact ⟨bs, x86BytesAt_of_prefix (hbs ▸ hp) he.1, blk⟩

theorem mem_of_stepOps {ops : List mach.MachOp} {st : EncStep} {op : mach.MachOp}
    (h : op ∈ stepOps ops st) : op ∈ ops :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem stepEncoded_kind0 {block : Nat → mach.MachOp → Prop}
    {run : Nat → List mach.MachOp → List mach.MachOp → Drop → Prop} {ops : List mach.MachOp} {addr : Nat}
    {st : EncStep} (hk : st.kind.val = 0) (hc : st.count.val = 1)
    (hb : ∀ op, stepOps ops st = [op] → EffectOp op → block addr op) :
    StepEncoded block run ops addr st := by
  unfold StepEncoded
  simp only [hk, ↓reduceIte]
  exact ⟨hc, hb⟩

/-- **Kind-0 steps on AArch64**: a one-op step whose effect op the code at `addr` holds as
`emit_op` writes it meets `StepEncoded`. -/
theorem a64_stepEncoded_kind0 {code : List Std.U8} {ops : List mach.MachOp} {addr : Nat}
    {st : EncStep} {run : Nat → List mach.MachOp → List mach.MachOp → Drop → Prop}
    (hf : ∀ op ∈ ops, EffectOp op → EncodedA64 op) (hk : st.kind.val = 0) (hc : st.count.val = 1)
    (he : ∀ op, stepOps ops st = [op] → EffectOp op → A64EmitsAt code addr op) :
    StepEncoded (a64BlockAt code) run ops addr st :=
  stepEncoded_kind0 hk hc fun op hop hE => a64BlockAt_of_emits (straight_of_effectOp hE)
    (hf op (mem_of_stepOps (hop ▸ List.mem_singleton_self op)) hE) (he op hop hE)

/-- **Kind-0 steps on x86-64**. -/
theorem x86_stepEncoded_kind0 {code : List Std.U8} {ops : List mach.MachOp} {addr : Nat}
    {st : EncStep} {run : Nat → List mach.MachOp → List mach.MachOp → Drop → Prop}
    (hf : ∀ op ∈ ops, EffectOp op → EncodedX86 op) (hk : st.kind.val = 0) (hc : st.count.val = 1)
    (he : ∀ op, stepOps ops st = [op] → EffectOp op → X86EmitsAt code addr op) :
    StepEncoded (x86BlockAt code) run ops addr st :=
  stepEncoded_kind0 hk hc fun op hop hE => x86BlockAt_of_emits (straight_of_effectOp hE)
    (hf op (mem_of_stepOps (hop ▸ List.mem_singleton_self op)) hE) (he op hop hE)

/-! ## Groups whose ops have no effect -/

theorem effectOp_of_B' {op : mach.MachOp} (h : effectOpB op = true) : EffectOp op := by
  cases op <;> simp_all [EffectOp, effectOpB]

theorem effectOpB_of {op : mach.MachOp} (h : EffectOp op) : effectOpB op = true := by
  cases op <;> simp_all [EffectOp, effectOpB]

theorem not_effectOp_of_B {op : mach.MachOp} (h : effectOpB op = false) : ¬ EffectOp op := by
  cases op <;> simp_all [EffectOp, effectOpB]

/-- No op of the step is an effect op (frame, control and runtime-call steps). -/
def noEffectStep (ops : List mach.MachOp) (st : EncStep) : Bool :=
  (stepOps ops st).all fun op => !effectOpB op

theorem groupEff_nil (m : MState) : groupEff [] {} m = m := by
  simp [groupEff, effOps]

/-- The empty run: no op of the prefix, the ISA stays at the step's address. -/
theorem groupRun_nil (L : LTS) (pcOf : L.St → Nat) (rel : MState → L.St → Prop) (addr : Nat) :
    GroupRun L pcOf rel rel addr (groupEff [] {}) (PreOps []) addr := by
  intro s m hpc hrel _
  exact ⟨s, Star.refl s, hpc, by rw [groupEff_nil]; exact hrel⟩

/-- A non-kind-0 step none of whose ops is an effect op meets `StepEncoded` with split 0 (all of
it is `MachEv`'s tail) whenever the empty prefix runs. -/
theorem stepEncoded_noEffect {block : Nat → mach.MachOp → Prop}
    {run : Nat → List mach.MachOp → List mach.MachOp → Drop → Prop} {ops : List mach.MachOp}
    {addr : Nat} {st : EncStep} (hk : st.kind.val ≠ 0) (hn : noEffectStep ops st = true)
    (hrun : run addr [] (stepOps ops st) {}) : StepEncoded block run ops addr st := by
  unfold StepEncoded
  simp only [hk, ↓reduceIte]
  refine ⟨0, Nat.zero_le _, fun op hop => ?_, by simp [prefixOk], {}, by simp [dropOk],
    by simpa using hrun⟩
  rw [List.drop_zero] at hop
  exact not_effectOp_of_B (by simpa using List.all_eq_true.1 hn op hop)

/-! ## The ISA group-run predicates

The run of a group's prefix ends related to its effect by the ISA's register relation, or, when
the step's tail starts with a call (`CallFunc` / `CallRt`) whose bytes the site's `bl` / `call`
already executed, with the link done: `x30` = the site's return address (AArch64, `bl` at `addr`:
`addr + 4`) or that address pushed (x86-64, `call rel32` at `addr`: `addr + 5`). That is the
state the tail's call edge (`MachEv`'s) starts from. A run's exit is `groupExit`: through a
trailing `Jcc` of the prefix to `lpc l`, the label's address (bound, as step addresses are, to the
validator's output), when the condition holds. -/

/-- The tail starts with a direct or runtime call. -/
def callHead : List mach.MachOp → Bool
  | .CallFunc .. :: _ | .CallRt .. :: _ => true
  | _ => false

/-- The Mach state with `x30` holding return address `ra`. -/
def a64Linked (ra : Nat) (m : MState) (s : A64St) : Prop :=
  RegsRel (m.set 30 (BitVec.ofNat 64 ra)) s

/-- The AArch64 end relation of a group at `addr` with tail `tail`. -/
def a64End (addr : Nat) (tail : List mach.MachOp) (m : MState) (s : A64St) : Prop :=
  RegsRel m s ∨ (callHead tail = true ∧ a64Linked (addr + 4) m s)

/-- The AArch64 group-run predicate (`lpc`: label addresses). -/
def a64GroupRunP (code : List Std.U8) (lpc : Nat → Nat) :
    Nat → List mach.MachOp → List mach.MachOp → Drop → Prop :=
  fun addr pre tail d => ∃ tailPc, GroupRunTo (a64LTS code) (·.pc) RegsRel (a64End addr tail) addr
    (groupEff pre d) (PreOps pre) (groupExit lpc pre tailPc)

/-- The Mach state after a `call`'s push of `ra` (SP lowered by 8, the word below the old SP). -/
def pushM (m : MState) (ra : BitVec 64) : MState :=
  { m with regs := Function.update m.regs 4 (m.regs 4 - 8), mem := m.mem.write64 (m.regs 4 - 8) ra }

/-- The Mach state with return address `ra` pushed. -/
def x86Pushed (ra : Nat) (m : MState) (s : X86St) : Prop :=
  RegsRelX86 (pushM m (BitVec.ofNat 64 ra)) s

/-- The x86-64 end relation of a group at `addr` with tail `tail`. -/
def x86End (addr : Nat) (tail : List mach.MachOp) (m : MState) (s : X86St) : Prop :=
  RegsRelX86 m s ∨ (callHead tail = true ∧ x86Pushed (addr + 5) m s)

/-- The x86-64 group-run predicate (`lpc`: label addresses). -/
def x86GroupRunP (code : List Std.U8) (lpc : Nat → Nat) :
    Nat → List mach.MachOp → List mach.MachOp → Drop → Prop :=
  fun addr pre tail d => ∃ tailPc, GroupRunTo (x86LTS code) (·.pc) RegsRelX86 (x86End addr tail)
    addr (groupEff pre d) (PreOps pre) (groupExit lpc pre tailPc)

/-- A run of effect ops that ends related by the register relation meets the AArch64 predicate. -/
theorem a64GroupRunP_of {code : List Std.U8} {lpc : Nat → Nat} {addr : Nat}
    {pre tail : List mach.MachOp} {d : Drop} {tailPc : Nat} (hp : pre.all effectOpB = true)
    (h : GroupRun (a64LTS code) (·.pc) RegsRel (a64End addr tail) addr (groupEff pre d) (PreOps pre)
      tailPc) : a64GroupRunP code lpc addr pre tail d :=
  ⟨tailPc, by rw [groupExit_const (getLast_ne_jcc hp)]; exact groupRunTo_of_groupRun h⟩

theorem x86GroupRunP_of {code : List Std.U8} {lpc : Nat → Nat} {addr : Nat}
    {pre tail : List mach.MachOp} {d : Drop} {tailPc : Nat} (hp : pre.all effectOpB = true)
    (h : GroupRun (x86LTS code) (·.pc) RegsRelX86 (x86End addr tail) addr (groupEff pre d)
      (PreOps pre) tailPc) : x86GroupRunP code lpc addr pre tail d :=
  ⟨tailPc, by rw [groupExit_const (getLast_ne_jcc hp)]; exact groupRunTo_of_groupRun h⟩

end BeamcProofs.Sim

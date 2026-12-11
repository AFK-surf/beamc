/-
**The first hop on the F0 sample, x86-64 (B4)**: the running plans of the three functions of
`stF0.mach` over the certified image's text `imgF0.text`.

* `startF0`: a running block starts at the first op of an encoder step (`stepsF0`), but not at a
  `Jcc` (its flags are the previous op's: the `Jcc` is in the block of the compare or the
  reduction check before it).
* `depF0`: the frame is up between `FrameEnter` and `FrameExit` (and before the `Ret` of a
  return site).
* The per-op plans: B3's local layout (`f0_local_layout_x86`) for the owned ops, the reduction
  group, the compare site, the frame ops, the tail jump to `beamc_xret`, the yield sites, the
  return site, `Trap`, and `ApplyPlanX86` (OPEN) for the call to the apply thunk.
-/
import BeamcProofs.Top.F0.LocalLayoutX86
import BeamcProofs.Sim.MachToIsa.X86SitePlan
import BeamcProofs.Top.F0.RedsSitesWitness
import BeamcProofs.Sim.F0.AbiWitness

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.F0.FirstHopX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Sim BeamcProofs.Spec BeamcProofs.Spec.Mach
open MachEv RunData CompiledData LocalLayoutX86 BeamcProofs.Sim.F0.AbiWitness
open BeamcProofs.Top (Lane BlockExit RelSeg)

set_option maxRecDepth 100000

/-! ## The tables -/

/-- A running block starts at op `k` of function `f`: the first op of an encoder step, not a
`Jcc`. -/
def startF0 (f k : Nat) : Bool :=
  (stepsOf f).any (fun st => st.first.val == k) &&
    (match (opsF0 f)[k]? with | some (.Jcc _ _) => false | _ => true)

theorem start_mem {f k : Nat} (h : startF0 f k = true) :
    k ∈ (stepsOf f).map (fun st => st.first.val) := by
  unfold startF0 at h
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨st, hm, he⟩, -⟩ := h
  exact List.mem_map.mpr ⟨st, hm, he⟩

/-- Op `k` of `f` starts an encoder step: there the program's op address (`Prog.retAddr`, the
address of the step containing the op) and B3's layout address (`addrF0`, the address of the first
step at or after the op) agree; inside a multi-op step (a site group) they need not. -/
def firstF0 (f k : Nat) : Bool := (stepsOf f).any (fun st => st.first.val == k)

theorem first_of_start {f k : Nat} (h : startF0 f k = true) : firstF0 f k = true := by
  unfold startF0 at h; unfold firstF0
  simp only [Bool.and_eq_true] at h; exact h.1

/-- The address facts of a program with F0's functions: op addresses agree with B3's layout at
every step start. -/
def AddrAgree (prog : Prog) : Prop :=
  ∀ f k, f < 3 → firstF0 f k = true → opAddrOf prog f k = addrF0 f k

def isJmpOpt : Option mach.MachOp → Bool
  | some (.Jmp _) => true
  | _ => false

def nonLocalOpt : Option mach.MachOp → Bool
  | some op => nonLocalOp op
  | none => false

def labelOpt : Option mach.MachOp → Bool
  | some (.Label _) => true
  | _ => false

/-- Every index B3's layout constrains is a step start: an owned op, the op after an owned local
op, a label and the op after it. -/
theorem layout_firsts : ∀ f, f < 3 → ∀ i, i < (opsF0 f).length →
    (ownF0 f i = true → firstF0 f i = true ∧ (nonLocalOpt (opsF0 f)[i]? = true ∨
      isJmpOpt (opsF0 f)[i]? = true ∨ firstF0 f (i + 1) = true)) ∧
    (labelOpt (opsF0 f)[i]? = true → firstF0 f i = true ∧ firstF0 f (i + 1) = true) := by
  decide

theorem label_first {f : Nat} (f3 : f < 3) {l : Std.U32} {k : Nat} (h : LabelAt (opsF0 f) l k) :
    firstF0 f k = true ∧ firstF0 f (k + 1) = true :=
  (layout_firsts f f3 k (List.getElem?_eq_some_iff.mp h).1).2 (by unfold LabelAt at h; rw [h]; rfl)

/-- **B3's layout over any address function agreeing with `addrF0` at the step starts.** -/
theorem layout_congr {f : Nat} (f3 : f < 3) {code : List Std.U8} {addr' : Nat → Nat}
    (hA : ∀ k, firstF0 f k = true → addr' k = addrF0 f k)
    (L : X86LocalLayout (opsF0 f) code (addrF0 f) (fun k => ownF0 f k = true)) :
    X86LocalLayout (opsF0 f) code addr' (fun k => ownF0 f k = true) where
  label i l hl := by
    obtain ⟨h1, h2⟩ := label_first f3 hl
    rw [hA _ h1, hA _ h2]; exact L.label i l hl
  straight i op o e st := by
    obtain ⟨h1, h2⟩ := (layout_firsts f f3 i (List.getElem?_eq_some_iff.mp e).1).1 o
    have h3 : firstF0 f (i + 1) = true := by
      rcases h2 with h | h | h
      · rw [e] at h; exact absurd st (not_localStraight_of_nonLocal h)
      · rw [e] at h
        cases op <;> simp [isJmpOpt] at h
        exact absurd st.1 (by simp [Straight])
      · exact h
    obtain ⟨bs, b, ha, r⟩ := L.straight i op o e st
    exact ⟨bs, by rw [hA _ h1]; exact b, by rw [hA _ h1, hA _ h3]; exact ha, r⟩
  jmp i l o e := by
    obtain ⟨h1, -⟩ := (layout_firsts f f3 i (List.getElem?_eq_some_iff.mp e).1).1 o
    obtain ⟨bs, d, b, dec, tg⟩ := L.jmp i l o e
    refine ⟨bs, d, by rw [hA _ h1]; exact b, dec, fun k hk => ?_⟩
    rw [hA _ h1, hA _ (label_first f3 hk).1]; exact tg k hk
  jcc i cc l o e := by
    obtain ⟨h1, h2⟩ := (layout_firsts f f3 i (List.getElem?_eq_some_iff.mp e).1).1 o
    have h3 : firstF0 f (i + 1) = true := by
      rcases h2 with h | h | h
      · rw [e] at h; simp [nonLocalOpt, nonLocalOp] at h
      · rw [e] at h; simp [isJmpOpt] at h
      · exact h
    obtain ⟨bs, d, b, dec, ha, tg⟩ := L.jcc i cc l o e
    refine ⟨bs, d, by rw [hA _ h1]; exact b, dec, by rw [hA _ h1, hA _ h3]; exact ha,
      fun k hk => ?_⟩
    rw [hA _ h1, hA _ (label_first f3 hk).1]; exact tg k hk

/-- The op after an owned local op starts a step. -/
theorem owned_next : ∀ f, f < 3 → ∀ i, i < (opsF0 f).length → ownF0 f i = true →
    nonLocalOpt (opsF0 f)[i]? = false → firstF0 f (i + 1) = true := by
  decide

theorem own_lt : ∀ f, f < 3 → ∀ st ∈ stepsOf f, st.first.val < (opsF0 f).length := by
  decide

theorem own_lt' {f i : Nat} (f3 : f < 3) (h : ownF0 f i = true) : i < (opsF0 f).length := by
  unfold ownF0 at h
  obtain ⟨st, hm, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  rw [← he.1.1]; exact own_lt f f3 st hm

/-- The firsts around an owned op that steps locally. -/
theorem owned_firsts {f : Nat} (f3 : f < 3) {m m' : MState} (h : ownF0 f m.pc = true)
    (step : MachStep (opsF0 f) m m') : firstF0 f m.pc = true ∧ firstF0 f (m.pc + 1) = true := by
  have lt := own_lt' f3 h
  refine ⟨((layout_firsts f f3 m.pc lt).1 h).1, owned_next f f3 m.pc lt h ?_⟩
  cases hop : (opsF0 f)[m.pc]? with
  | none => rfl
  | some op =>
    cases hn : nonLocalOp op
    · simp [nonLocalOpt, hn]
    · exfalso
      cases step <;> simp_all [nonLocalOp] <;> (subst_vars; simp [nonLocalOp] at hn)

theorem firsts0 : (stepsOf 0).map (fun st => st.first.val) = [0, 1, 2] := by decide

/-- The frame of function `f` is up at op `k`. -/
def depF0 (f k : Nat) : Bool :=
  (f == 1 && ((1 ≤ k && k ≤ 10) || (13 ≤ k && k ≤ 19))) ||
    (f == 2 && ((1 ≤ k && k ≤ 12) || (15 ≤ k && k ≤ 23)))

/-- The F0 reduction sites. -/
abbrev costsF0 : Nat → Option Nat := imgF0.redsSites

/-- `bs` stands at `p` in the code, by evaluation. -/
theorem bytesAt_of {code bs : List Std.U8} {p : Nat}
    (h : ((code.drop p).take bs.length == bs && decide (p + bs.length ≤ code.length)) = true) :
    X86BytesAt code p bs := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨htake, hlen⟩ := h
  refine ⟨code.take p, code.drop (p + bs.length), ?_, ?_⟩
  · conv_lhs => rw [← List.take_append_drop p code]
    rw [List.append_assoc]
    congr 1
    conv_lhs => rw [← List.take_append_drop bs.length (code.drop p)]
    rw [htake, List.drop_drop]
  · simp only [List.length_take]; omega

/-- No reduction site in `[lo, hi)`. -/
def noSiteIn (lo hi : Nat) : Bool := (List.range (hi - lo)).all (fun i => costsF0 (lo + i) == none)

theorem noSiteIn_spec {lo hi : Nat} (h : noSiteIn lo hi = true) :
    ∀ p, lo ≤ p → p < hi → costsF0 p = none := by
  intro p hlo hhi
  unfold noSiteIn at h
  have := List.all_eq_true.mp h (p - lo) (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at this
  rwa [show lo + (p - lo) = p by omega] at this

section

variable {W : Type} {relocs : List Reloc} {abi : EventABI X86St W} {runtime : Runtime W}
  {mabi : Abi} {prog : Prog} {tbl : AbiTable W} {ret : Nat} {codeF0 : List Std.U8}

/-- **The relocation fact the plans use** (`ENC-EXTERN-RELOC`, on the object's relocation table):
no instruction in the functions' code `[0, 117)`, in `beamc_xret` and the cold copy and yield
tail before its `jmp` `[336, 349)`, in the return stub `[356, 366)` or in the x-entries
`[310, 329)` is an external branch or relocated; and the code is the certified text, padded. -/
def BodyPlain (code : List Std.U8) (relocs : List Reloc) : Prop :=
  (∃ pad, code = imgF0.text ++ pad) ∧
  ∀ p, (p < 117 ∨ (336 ≤ p ∧ p < 349) ∨ (356 ≤ p ∧ p < 366) ∨ (310 ≤ p ∧ p < 329)) →
    ¬ X86ExternAt code relocs p ∧ X86NoRelocAt code relocs p

/-- Bytes of the certified text stand at the same place in a padded code. -/
theorem bytesAt_pad {code pad bs : List Std.U8} {p : Nat} (h : X86BytesAt code p bs) :
    X86BytesAt (code ++ pad) p bs := by
  obtain ⟨pre, post, e, hl⟩ := h
  exact ⟨pre, post ++ pad, by rw [e]; simp, hl⟩

theorem BodyPlain.bytes (plain : BodyPlain codeF0 relocs) {p : Nat} {bs : List Std.U8}
    (h : X86BytesAt imgF0.text p bs) : X86BytesAt codeF0 p bs := by
  obtain ⟨⟨pad, rfl⟩, -⟩ := plain
  exact bytesAt_pad h

theorem BodyPlain.len (plain : BodyPlain codeF0 relocs) : 402 ≤ codeF0.length := by
  obtain ⟨⟨pad, rfl⟩, -⟩ := plain
  have : imgF0.text.length = 402 := by decide
  rw [List.length_append]; omega

theorem BodyPlain.get (plain : BodyPlain codeF0 relocs) {p : Nat} (hp : p < 402) :
    codeF0[p]? = imgF0.text[p]? := by
  obtain ⟨⟨pad, rfl⟩, -⟩ := plain
  have : imgF0.text.length = 402 := by decide
  exact List.getElem?_append_left (by omega)

theorem BodyPlain.layout (plain : BodyPlain codeF0 relocs) {ops : List mach.MachOp}
    {addr : Nat → Nat} {own : Nat → Prop} (h : X86LocalLayout ops imgF0.text addr own) :
    X86LocalLayout ops codeF0 addr own where
  label := h.label
  straight i op o e st := by
    obtain ⟨bs, b, r⟩ := h.straight i op o e st
    exact ⟨bs, plain.bytes b, r⟩
  jmp i l o e := by
    obtain ⟨bs, d, b, r⟩ := h.jmp i l o e
    exact ⟨bs, d, plain.bytes b, r⟩
  jcc i cc l o e := by
    obtain ⟨bs, d, b, r⟩ := h.jcc i cc l o e
    exact ⟨bs, d, plain.bytes b, r⟩

theorem BodyPlain.reduction (plain : BodyPlain codeF0 relocs) {s t : X86St} {c : Nat} {taken : Bool}
    (h : X86Reduction imgF0.text s c taken t) : X86Reduction codeF0 s c taken t := by
  rcases h with ⟨a, b, o, i, d0, d1, d2, d3, h1, h2, h3, h4, h5, h6, h7, h8⟩ |
    ⟨a, b, o, i, d0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · exact Or.inl ⟨a, b, o, i, d0, d1, d2, d3, h1, h2, plain.bytes h3, h4, plain.bytes h5, h6, h7, h8⟩
  · exact Or.inr ⟨a, b, o, i, d0, h1, h2, plain.bytes h3, h4, plain.bytes h5, h6, h7, h8⟩

theorem zoneF0 (plain : BodyPlain codeF0 relocs) {lo hi : Nat} (hhi : hi ≤ 117)
    (sites : noSiteIn lo hi = true) : X86PlainZone codeF0 relocs costsF0 lo hi := by
  refine ⟨by have := plain.len; omega, fun p hlo hp => ?_⟩
  obtain ⟨a, b⟩ := plain.2 p (Or.inl (by omega))
  exact ⟨noSiteIn_spec sites p hlo hp, a, b⟩

theorem zoneStub (plain : BodyPlain codeF0 relocs) {lo hi : Nat}
    (hr : (336 ≤ lo ∧ hi ≤ 349) ∨ (356 ≤ lo ∧ hi ≤ 366))
    (sites : noSiteIn lo hi = true) : X86PlainZone codeF0 relocs costsF0 lo hi := by
  refine ⟨by have := plain.len; omega, fun p hlo hp => ?_⟩
  obtain ⟨a, b⟩ := plain.2 p (Or.inr (by omega))
  exact ⟨noSiteIn_spec sites p hlo hp, a, b⟩

theorem pcOfF0 : ∀ s, (x86RedsBackend codeF0).pc s = s.pc := fun _ => rfl

/-- The F0 plan of a running block (what `runningPlan_of` asks for, at a non-label op). -/
abbrev PlanF0 (codeF0 : List Std.U8) (relocs : List Reloc) (abi : EventABI X86St W) (runtime : Runtime W) (mabi : Abi)
    (prog : Prog) (tbl : AbiTable W) (ret : Nat) (t : EventState X86St W) (ms : State W) : Prop :=
  ∃ n u, Lane (X86Edge codeF0 relocs abi runtime (x86RedsBackend codeF0) costsF0) (EventFinal abi)
      n t u ∧
    X86Exit codeF0 relocs abi runtime (x86RedsBackend codeF0) costsF0 mabi prog tbl ret depF0 startF0
      ms u

/-- **An owned op of F0** (`owned_plan` on B3's layout): the F0 facts by evaluation. -/
theorem owned_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (hP : prog.funcs = stF0.mach.functions.val.map (·.ops.val))
    (addr : AddrAgree prog)
    {t : EventState X86St W} {ms : State W} {m' : MState} {f : Nat}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (frames : ms.frames = []) (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi depF0 prog ms) (facts : TopFacts depF0 prog ms) (hf : ms.func = f) (f3 : f < 3)
    (mstep : MachStep (opsF0 f) ms.m m')
    (owned : ownF0 f ms.m.pc = true)
    (start' : startF0 f m'.pc = true)
    (zone : noSiteIn (addrF0 f ms.m.pc) (localEnd (addrF0 f) ms.m.pc) = true)
    (body : localEnd (addrF0 f) ms.m.pc ≤ 117)
    (moves : addrF0 f m'.pc ≠ addrF0 f ms.m.pc)
    (depth : depF0 f m'.pc = depF0 f ms.m.pc)
    (keep : ∀ r, r = 4 ∨ r = 13 ∨ r = 15 → m'.regs r = ms.m.regs r)
    (mem : m'.mem = ms.m.mem) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  subst hf
  obtain ⟨x, world⟩ := t
  have fn := funcs_opsF0 hP (f := ms.func) (by rw [f0_functions_x86]; exact f3)
  have layout := layout_congr f3 (fun k hk => addr _ k f3 hk)
    (plain.layout (f0_local_layout_x86 (f := ms.func) (by rw [f0_functions_x86]; exact f3)))
  obtain ⟨h1, h2⟩ := owned_firsts f3 owned mstep
  have top' : TopRet mabi depF0 prog { ms with m := m' } :=
    top.keep (keep 4 (Or.inl rfl)) mem depth
  have zone' : X86PlainZone codeF0 relocs costsF0 (opAddrOf prog ms.func ms.m.pc)
      (localEnd (opAddrOf prog ms.func) ms.m.pc) := by
    unfold localEnd; rw [addr _ _ f3 h1, addr _ _ f3 h2]; exact zoneF0 plain body zone
  have facts' : TopFacts depF0 prog { ms with m := m' } :=
    facts.keep mstep.env_eq (keep 4 (Or.inl rfl)) depth
  exact owned_plan quiet pcOfF0 running pending frames rel fn layout owned mstep top' facts' start' zone'
    keep (by rw [mem]) (by rw [addr _ _ f3 (first_of_start start'), addr _ _ f3 h1]; exact moves)

/-- Op `k` of function `f` of a program with F0's functions. -/
theorem opAt_f0 (hP : prog.funcs = stF0.mach.functions.val.map (·.ops.val)) {f : Nat} (f3 : f < 3)
    (k : Nat) : prog.opAt f k = (opsF0 f)[k]? := by
  unfold Prog.opAt
  rw [funcs_opsF0 hP (by rw [f0_functions_x86]; exact f3)]
  rfl

/-- The native pc of a related state at op `k` of `f`. -/
theorem pc_f0 (addr : AddrAgree prog) {t : EventState X86St W}
    {ms : State W} {f : Nat} (f3 : f < 3) (hf : ms.func = f) (hfirst : firstF0 f ms.m.pc = true)
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu) :
    t.cpu.pc = addrF0 f ms.m.pc := by
  rw [rel.match_.1, hf, addr f _ f3 hfirst]

/-- No reduction site at a `ud2` of the F0 code. -/
theorem trapNoSiteF0 (plain : BodyPlain codeF0 relocs) :
    ∀ p, X86BytesAt codeF0 p [15#u8, 11#u8] → costsF0 p = none := by
  have key : ∀ p, p < 402 → costsF0 p ≠ none → imgF0.text[p]? ≠ some 15#u8 := by decide
  have sites : ∀ q ∈ CompiledData.tablesF0.redsSites.getD [], q.1 < 402 := by decide
  intro p hb
  by_contra h
  have lt : p < 402 := by
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
    simp only [costsF0, imgF0, Image.ofCompiled, Option.map_eq_some_iff] at hc
    obtain ⟨q, hq, rfl⟩ := hc
    have := List.find?_some hq
    simp only [beq_iff_eq] at this
    rw [← this]; exact sites q (List.mem_of_find?_eq_some hq)
  obtain ⟨pre, post, hcode, hpre⟩ := hb
  have at15 : codeF0[p]? = some 15#u8 := by rw [hcode, ← hpre]; simp
  rw [plain.get lt] at at15
  exact key p lt h at15

/-- **`f/0`** (`MovRI r0 687; Ret; Trap`). -/
theorem plan_fn0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (hP : prog.funcs = stF0.mach.functions.val.map (·.ops.val))
    (addr : AddrAgree prog) (landing : prog.entryRet.toNat = ret)
    {t : EventState X86St W} {ms : State W}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (frames : ms.frames = []) (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi depF0 prog ms) (facts : TopFacts depF0 prog ms) (hf : ms.func = 0)
    (starts : startF0 0 ms.m.pc = true) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  have hpc := pc_f0 addr (by decide) hf (first_of_start starts) rel
  have hop : ∀ k, prog.opAt ms.func k = (opsF0 0)[k]? := fun k => by rw [hf]; exact opAt_f0 hP (by decide) k
  have : ms.m.pc = 0 ∨ ms.m.pc = 1 ∨ ms.m.pc = 2 := by
    have mem := start_mem starts
    rw [firsts0] at mem
    simpa using mem
  rcases this with h0 | h1 | h2
  · have hi : (opsF0 0)[ms.m.pc]? = some (.MovRI 0#u8 687#u64) := by rw [h0]; rfl
    have gpr : IsGpr (0#u8) := by unfold IsGpr; decide
    refine owned_f0 quiet plain hP addr running pending frames rel top facts hf (by decide)
      (MachStep.movRI hi gpr) (by rw [h0]; decide) (by show startF0 0 (ms.m.pc + 1) = true; rw [h0]; decide)
      (by rw [h0]; decide) (by rw [h0]; decide) (by show addrF0 0 (ms.m.pc + 1) ≠ _; rw [h0]; decide)
      (by show depF0 0 (ms.m.pc + 1) = _; rw [h0]; decide) ?_ rfl
    rintro r (rfl | rfl | rfl) <;> simp [MState.set, MState.adv, Function.update]
  · obtain ⟨noExt, noRel⟩ := plain.2 (t.cpu.pc) (by rw [hpc, h1]; decide)
    exact retTop_plan quiet pcOfF0 running pending rel top (by rw [hop, h1]; rfl) frames landing
      (by rw [hf, h1]; decide) (by rw [hpc, h1]; exact plain.bytes (bytesAt_of (by decide))) noExt noRel
      (by rw [hpc, h1]; decide)
  · exact trap_plan quiet pcOfF0 (trapNoSiteF0 plain) running (by rw [hop, h2]; rfl)
      (by rw [hpc, h2]; exact plain.bytes (bytesAt_of (by decide)))

/-- **The program facts of F0 the plans read** (on `progS`, #1155 / #1194, by `rfl` / `decide`). -/
structure ProgF0 (mabi : Abi) (prog : Prog) (ret : Nat) : Prop where
  funcs : prog.funcs = stF0.mach.functions.val.map (·.ops.val)
  addr : AddrAgree prog
  frame : ∀ f, f = 1 ∨ f = 2 → prog.frameSize f = 8
  saved : ∀ f, f = 1 ∨ f = 2 → prog.saved Arch.x86 f = []
  xret : prog.xret.toNat = 336
  entryRet : prog.entryRet.toNat = ret
  funcAt : ∀ a, prog.funcAt a = none
  xoff : mabi.ctxOff (.xReg 0) = 104
  guard : 8 ≤ mabi.stackGuard
  real : mabi = abiReal
  /-- The stack-map rows of the two yield calls (`stackRootsS`): none in `module_info/0`, the
  frame slot `[rsp + 0]` in `module_info/1`. -/
  roots1 : prog.stackRoots 1 16 = some []
  roots2 : prog.stackRoots 2 19 = some [.slot 0]

/-- The common shape of an F0 case: a running related block start at op `k` of `f`. -/
structure AtF0 (prog : Prog) (mabi : Abi) (t : EventState X86St W) (ms : State W) (f k : Nat) :
    Prop where
  running : ms.outcome = .running
  pending : ms.proc.pendingExit = none
  frames : ms.frames = []
  rel : IsaMachEvRelX86 mabi prog ms t.cpu
  top : TopRet mabi depF0 prog ms
  facts : TopFacts depF0 prog ms
  hf : ms.func = f
  hk : ms.m.pc = k
  first : firstF0 f k = true

theorem ProgF0.addr_eq (P : ProgF0 mabi prog ret) {f k : Nat} (f3 : f < 3)
    (h : firstF0 f k = true) : opAddrOf prog f k = addrF0 f k := P.addr f k f3 h

theorem AtF0.pc {t : EventState X86St W} {ms : State W} {f k : Nat} (P : ProgF0 mabi prog ret)
    (f3 : f < 3) (h : AtF0 prog mabi t ms f k) : t.cpu.pc = addrF0 f k := by
  rw [h.rel.match_.1, h.hf, h.hk, P.addr f k f3 h.first]

theorem AtF0.op {t : EventState X86St W} {ms : State W} {f k : Nat} (P : ProgF0 mabi prog ret)
    (f3 : f < 3) (h : AtF0 prog mabi t ms f k) (j : Nat) :
    prog.opAt ms.func (ms.m.pc + j) = (opsF0 f)[k + j]? := by
  rw [h.hf, h.hk]; exact opAt_f0 P.funcs f3 _

/-- `FrameEnter 8` (`sub rsp, 8`) at op `k` of `f` (`module_info/0,1`, op 0). -/
theorem frameEnter_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {t : EventState X86St W} {ms : State W} {f : Nat}
    (hf12 : f = 1 ∨ f = 2) (h : AtF0 prog mabi t ms f 0) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  have f3 : f < 3 := by omega
  have hpc := h.pc P f3
  have hop : prog.opAt ms.func ms.m.pc = some (.FrameEnter 8#u32) := by
    have := h.op P f3 0; simp only [Nat.add_zero] at this; rw [this]
    rcases hf12 with rfl | rfl <;> rfl
  obtain ⟨noExt, noRel⟩ := plain.2 t.cpu.pc (by rw [hpc]; rcases hf12 with rfl | rfl <;> decide)
  refine frameEnter_plan quiet pcOfF0 h.running h.pending h.frames h.rel h.top hop (by decide)
    (by decide) (by rw [h.hf]; exact P.saved f hf12) (by rw [h.hf]; exact P.frame f hf12)
    (by have := P.guard; exact this) (by rw [h.hf, h.hk]; rcases hf12 with rfl | rfl <;> decide)
    (by rw [h.hf, h.hk]; rcases hf12 with rfl | rfl <;> decide)
    (by rw [h.hf, h.hk]; rcases hf12 with rfl | rfl <;> decide) h.facts (by decide)
    (by rw [hpc]; rcases hf12 with rfl | rfl <;> exact plain.bytes (bytesAt_of (by decide))) noExt noRel
    (by rw [hpc]; rcases hf12 with rfl | rfl <;> decide)
    (by rw [hpc, h.hf, h.hk]; rcases hf12 with rfl | rfl <;> (rw [P.addr_eq] <;> decide))

/-- `FrameExit 8` (`add rsp, 8`) at op `k` of `f`, before the tail jump. -/
theorem frameExit_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {t : EventState X86St W} {ms : State W} {f k : Nat}
    (hfk : (f = 1 ∧ k = 10) ∨ (f = 2 ∧ k = 12)) (h : AtF0 prog mabi t ms f k) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  have hf12 : f = 1 ∨ f = 2 := by omega
  have f3 : f < 3 := by omega
  have hpc := h.pc P f3
  have hop : prog.opAt ms.func ms.m.pc = some (.FrameExit 8#u32) := by
    have := h.op P f3 0; simp only [Nat.add_zero] at this; rw [this]
    rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  obtain ⟨noExt, noRel⟩ := plain.2 t.cpu.pc (by rw [hpc]; rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  refine frameExit_plan quiet pcOfF0 h.running h.pending h.frames h.rel h.top hop (by decide)
    (by decide) (by rw [h.hf]; exact P.saved f hf12) (by rw [h.hf]; exact P.frame f hf12)
    (by rw [h.hf, h.hk]; rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by rw [h.hf, h.hk]; rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by rw [h.hf, h.hk]; rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) h.facts (by decide)
    (by have := P.guard; exact this)
    (by rw [hpc]; rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact plain.bytes (bytesAt_of (by decide))) noExt noRel
    (by rw [hpc]; rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    (by rw [hpc, h.hf, h.hk]; rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [P.addr_eq] <;> decide))

/-- `Trap` at op `k` of `f`. -/
theorem trap_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret)
    {t : EventState X86St W} {ms : State W} {f k : Nat}
    (hfk : (f = 1 ∧ k = 12) ∨ (f = 2 ∧ k = 14)) (h : AtF0 prog mabi t ms f k) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  have f3 : f < 3 := by omega
  have hpc := h.pc P f3
  have hop : prog.opAt ms.func ms.m.pc = some .Trap := by
    have := h.op P f3 0; simp only [Nat.add_zero] at this; rw [this]
    rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  exact trap_plan quiet pcOfF0 (trapNoSiteF0 plain) h.running hop
    (by rw [hpc]; rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact plain.bytes (bytesAt_of (by decide)))

/-- Whether an op is a label. -/
def isLabelOp : Option mach.MachOp → Bool
  | some (.Label _) => true
  | _ => false

/-- Whether an op is `Label l`. -/
def labelIs (l : Nat) : Option mach.MachOp → Bool
  | some (.Label x) => x.val == l
  | _ => false

/-- **A reduction group** (`AluRI Sub r14 1; Jcc Le L`) at op `k` of `f`, its label at `K`: the
F0 facts by evaluation at the call. -/
theorem reds_f0_at (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret)
    {t : EventState X86St W} {ms : State W} {f k K : Nat} (f3 : f < 3)
    (h : AtF0 prog mabi t ms f k)
    (hown : ownF0 f k = true ∧ ownF0 f (k + 1) = true)
    (hops : (opsF0 f)[k]? = some (.AluRI .Sub 14#u8 1#i32) ∧ (opsF0 f)[k + 1]? = some (.Jcc .Le 5#u32))
    (hlab : (opsF0 f)[K]? = some (.Label 5#u32))
    (huniq : ∀ j, j < (opsF0 f).length → labelIs 5 (opsF0 f)[j]? = true → j = K)
    (haway : ¬ (addrF0 f (k + 1) ≤ addrF0 f K ∧ addrF0 f K < addrF0 f (k + 1 + 1)))
    (hsite : costsF0 (addrF0 f k) = some 1)
    (hdep : depF0 f (k + 1 + 1) = depF0 f k ∧ depF0 f K = depF0 f k)
    (hstart : startF0 f (k + 1 + 1) = true ∧ startF0 f K = true)
    (inText : addrF0 f k < codeF0.length)
    (hfst : firstF0 f (k + 1) = true ∧ firstF0 f K = true ∧ firstF0 f (k + 1 + 1) = true) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  have hpc := h.pc P f3
  obtain ⟨x, world⟩ := t
  simp only at hpc
  have fn := funcs_opsF0 P.funcs (f := ms.func) (by rw [h.hf, f0_functions_x86]; exact f3)
  have layout := layout_congr (f := ms.func) (by rw [h.hf]; exact f3)
    (fun j hj => P.addr _ j (by rw [h.hf]; exact f3) hj)
    (plain.layout (f0_local_layout_x86 (f := ms.func) (by rw [h.hf, f0_functions_x86]; exact f3)))
  have lab : ∀ j, LabelAt (opsF0 ms.func) 5#u32 j → j = K := by
    intro j hj
    rw [h.hf] at hj
    unfold LabelAt at hj
    exact huniq j (List.getElem?_eq_some_iff.mp hj).1 (by rw [hj]; rfl)
  obtain ⟨taken, tgt, check⟩ := BeamcProofs.Top.F0.RedsSitesWitness.f0_reds_sites_x86 (p := addrF0 f k) hsite x hpc
  refine reds_plan quiet h.running h.pending h.frames h.rel fn layout
    (by rw [h.hf, h.hk]; exact hown.1) (by rw [h.hf, h.hk]; exact hown.2)
    (by rw [h.hf, h.hk]; exact hops.1) (by rw [h.hf, h.hk]; exact hops.2)
    ⟨K, by rw [h.hf]; exact hlab⟩ ?_ (by rw [hpc]; exact inText) (by rw [hpc]; exact hsite) (plain.reduction check)
    h.top ?_ ?_ h.facts
  · intro j hj
    rw [lab j hj, h.hf, h.hk, P.addr_eq f3 hfst.1, P.addr_eq f3 hfst.2.1, P.addr_eq f3 hfst.2.2]
    exact haway
  · rintro p (rfl | ⟨j, hj, hp⟩)
    · rw [h.hf, h.hk]; exact hdep.1
    · rw [hp, lab j hj, h.hf, h.hk]; exact hdep.2
  · rintro p (rfl | ⟨j, hj, hp⟩)
    · rw [h.hf, h.hk]; exact hstart.1
    · rw [hp, lab j hj, h.hf]; exact hstart.2

theorem reds_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret)
    {t : EventState X86St W} {ms : State W} {f k : Nat}
    (hfk : (f = 1 ∧ k = 1) ∨ (f = 2 ∧ k = 2)) (h : AtF0 prog mabi t ms f k) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact reds_f0_at (K := 13) quiet plain P (by decide) h (by decide) ⟨rfl, rfl⟩ rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.lt_of_lt_of_le (by decide) plain.len) (by decide)
  · exact reds_f0_at (K := 15) quiet plain P (by decide) h (by decide) ⟨rfl, rfl⟩ rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (Nat.lt_of_lt_of_le (by decide) plain.len) (by decide)

/-- **An owned op that sets one register `d` ∉ {SP, heap, ctx}** at op `k` of `f`. -/
theorem setOp_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {t : EventState X86St W} {ms : State W} {f k d : Nat}
    {v : BitVec 64} (f3 : f < 3) (h : AtF0 prog mabi t ms f k)
    (mstep : MachStep (opsF0 f) ms.m (ms.m.set d v).adv) (hd : d ≠ 4 ∧ d ≠ 13 ∧ d ≠ 15)
    (owned : ownF0 f k = true) (start' : startF0 f (k + 1) = true)
    (zone : noSiteIn (addrF0 f k) (localEnd (addrF0 f) k) = true)
    (body : localEnd (addrF0 f) k ≤ 117) (moves : addrF0 f (k + 1) ≠ addrF0 f k)
    (depth : depF0 f (k + 1) = depF0 f k) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  have hk := h.hk
  refine owned_f0 quiet plain P.funcs P.addr h.running h.pending h.frames h.rel h.top h.facts h.hf f3
    mstep (by rw [hk]; exact owned) (by show startF0 f (ms.m.pc + 1) = true; rw [hk]; exact start')
    (by rw [hk]; exact zone) (by rw [hk]; exact body)
    (by show addrF0 f (ms.m.pc + 1) ≠ _; rw [hk]; exact moves)
    (by show depF0 f (ms.m.pc + 1) = _; rw [hk]; exact depth) ?_ rfl
  rintro r (rfl | rfl | rfl) <;>
    simp [MState.set, MState.adv, Function.update_of_ne (Ne.symm hd.1),
      Function.update_of_ne (Ne.symm hd.2.1), Function.update_of_ne (Ne.symm hd.2.2)]

/-- **`Jmp L`** at op `k` of `f`, the label at `K`. -/
theorem jmp_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {t : EventState X86St W} {ms : State W} {f k K : Nat} {l : Std.U32}
    (f3 : f < 3) (h : AtF0 prog mabi t ms f k)
    (hop : (opsF0 f)[k]? = some (.Jmp l)) (hlab : (opsF0 f)[K]? = some (.Label l))
    (owned : ownF0 f k = true) (start' : startF0 f K = true)
    (zone : noSiteIn (addrF0 f k) (localEnd (addrF0 f) k) = true)
    (body : localEnd (addrF0 f) k ≤ 117) (moves : addrF0 f K ≠ addrF0 f k)
    (depth : depF0 f K = depF0 f k) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  have hk := h.hk
  refine owned_f0 quiet plain P.funcs P.addr h.running h.pending h.frames h.rel h.top h.facts h.hf f3
    (m' := ms.m.goto K) (MachStep.jmp (by rw [hk]; exact hop) hlab) (by rw [hk]; exact owned) start'
    (by rw [hk]; exact zone) (by rw [hk]; exact body) (by rw [hk]; exact moves)
    (by show depF0 f K = _; rw [hk]; exact depth) (fun _ _ => rfl) rfl

/-- The owned register ops of F0. -/
theorem f0_gpr0 : IsGpr (0#u8) := by unfold IsGpr; decide
theorem f0_gpr1 : IsGpr (1#u8) := by unfold IsGpr; decide
theorem f0_gpr7 : IsGpr (7#u8) := by unfold IsGpr; decide
theorem f0_gpr4 : IsGpr (4#u8) := by unfold IsGpr; decide

theorem movRI_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {t : EventState X86St W} {ms : State W} {f k : Nat}
    (hfk : (f = 1 ∧ k = 4) ∨ (f = 2 ∧ k = 5)) (h : AtF0 prog mabi t ms f k) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hop : (opsF0 1)[ms.m.pc]? = some (.MovRI 0#u8 1995#u64) := by rw [h.hk]; rfl
    exact setOp_f0 quiet plain P (by decide) h (MachStep.movRI hop f0_gpr0) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hop : (opsF0 2)[ms.m.pc]? = some (.MovRI 1#u8 1995#u64) := by rw [h.hk]; rfl
    exact setOp_f0 quiet plain P (by decide) h (MachStep.movRI hop f0_gpr1) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem movRR_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {t : EventState X86St W} {ms : State W}
    (h : AtF0 prog mabi t ms 2 1) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  have hop : (opsF0 2)[ms.m.pc]? = some (.MovRR 0#u8 7#u8) := by rw [h.hk]; rfl
  exact setOp_f0 quiet plain P (by decide) h (MachStep.movRR hop f0_gpr0 f0_gpr7) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem load_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {t : EventState X86St W} {ms : State W}
    (h : AtF0 prog mabi t ms 2 19) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  have hop : (opsF0 2)[ms.m.pc]? = some (.Load 0#u8 4#u8 0#i32) := by rw [h.hk]; rfl
  exact setOp_f0 quiet plain P (by decide) h (MachStep.load hop f0_gpr0 f0_gpr4) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem jmpBack_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {t : EventState X86St W} {ms : State W} {f k : Nat}
    (hfk : (f = 1 ∧ k = 16) ∨ (f = 2 ∧ k = 20)) (h : AtF0 prog mabi t ms f k) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact jmp_f0 (K := 3) (l := 6#u32) quiet plain P (by decide) h (by rfl) (by rfl) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact jmp_f0 (K := 4) (l := 6#u32) quiet plain P (by decide) h (by rfl) (by rfl) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)

theorem far_ctx (c : BitVec 64) : Far (c + BitVec.ofNat 64 8) (c + BitVec.ofNat 64 104) ∧
    Far (c + BitVec.ofNat 64 8) (c + BitVec.ofNat 64 112) := by
  unfold Far
  have e1 : c + BitVec.ofNat 64 8 - (c + BitVec.ofNat 64 104) =
      BitVec.ofNat 64 8 - BitVec.ofNat 64 104 := by ring
  have e2 : c + BitVec.ofNat 64 8 - (c + BitVec.ofNat 64 112) =
      BitVec.ofNat 64 8 - BitVec.ofNat 64 112 := by ring
  rw [e1, e2]
  decide

/-- **`Store r → [r15 + 0x68 + 8 i]`** (a `ctx` x register) at op `k` of `f`. -/
theorem storeCtx_f0_at (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {t : EventState X86St W} {ms : State W} {f k i : Nat}
    {r : Std.U8} {off : Std.I32} (f3 : f < 3) (h : AtF0 prog mabi t ms f k)
    (hop : (opsF0 f)[k]? = some (.Store r 15#u8 off)) (hr : r.val < 16)
    (hi : i < 2) (hoff : off.bv.signExtend 64 = BitVec.ofNat 64 (104 + 8 * i))
    (owned : ownF0 f k = true) (start' : startF0 f (k + 1) = true)
    (zone : noSiteIn (addrF0 f k) (localEnd (addrF0 f) k) = true)
    (body : localEnd (addrF0 f) k ≤ 117) (moves : addrF0 f (k + 1) ≠ addrF0 f k)
    (depth : depF0 f (k + 1) = depF0 f k) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  have hk := h.hk
  have hf := h.hf
  obtain ⟨x, world⟩ := t
  have rel := h.rel
  have fn := funcs_opsF0 P.funcs (f := ms.func) (by rw [hf, f0_functions_x86]; exact f3)
  have layout := layout_congr (f := ms.func) (by rw [hf]; exact f3)
    (fun j hj => P.addr _ j (by rw [hf]; exact f3) hj)
    (plain.layout (f0_local_layout_x86 (f := ms.func) (by rw [hf, f0_functions_x86]; exact f3)))
  have h1 : firstF0 f k = true := h.first
  have h2 : firstF0 f (k + 1) = true := first_of_start start'
  have gpr : IsGpr r := by unfold IsGpr; omega
  have gpr15 : IsGpr (15#u8) := by unfold IsGpr; decide
  have mstep : MachStep (opsF0 ms.func) ms.m (ms.m.store64 r.val (15#u8).val off).adv :=
    MachStep.store (by rw [hf, hk]; exact hop) gpr gpr15
  have hreal := P.real
  subst hreal
  have haddr : ms.m.addr (15#u8).val off =
      ms.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff (.xReg i)) := by
    unfold MState.addr
    rw [hoff]
    have := rel.ctx
    simp only [Arch.x86] at this
    rw [show (15#u8 : Std.U8).val = 15 from rfl, this]
    rfl
  have depth' : depF0 ms.func (ms.m.pc + 1) = depF0 ms.func ms.m.pc := by rw [hf, hk]; exact depth
  have top' := TopRet.store (r := r.val) (b := (15#u8).val) (off := off) h.top depth'
    (fun bs _ lo hi => by
      rw [haddr]
      exact apart_ctx rel.sep (show i < abiReal.xRegs by simp [abiReal]; omega) (by omega) hi)
  have facts' : TopFacts depF0 prog { ms with m := (ms.m.store64 r.val (15#u8).val off).adv } :=
    h.facts.keep rfl rfl depth'
  have zone' : X86PlainZone codeF0 relocs costsF0 (opAddrOf prog ms.func ms.m.pc)
      (localEnd (opAddrOf prog ms.func) ms.m.pc) := by
    unfold localEnd
    rw [hf, hk, P.addr_eq f3 h1, P.addr_eq f3 h2]; exact zoneF0 plain body zone
  refine owned_plan quiet pcOfF0 h.running h.pending h.frames rel fn layout
    (by rw [hf, hk]; exact owned) mstep top' facts'
    (by show startF0 ms.func (ms.m.pc + 1) = true; rw [hf, hk]; exact start') zone'
    (fun _ _ => rfl) ?_
    (by show opAddrOf prog ms.func (ms.m.pc + 1) ≠ _
        rw [hf, hk, P.addr_eq f3 h1, P.addr_eq f3 h2]; exact moves)
  show (ms.m.mem.write64 (ms.m.addr (15#u8).val off) (ms.m.regs r.val)).read64 _ = _
  rw [haddr]
  apply read64_write64_far
  have hc := far_ctx ms.proc.ctxAddr
  interval_cases i
  · exact hc.1
  · exact hc.2

theorem storeCtx_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {t : EventState X86St W} {ms : State W} {f k : Nat}
    (hfk : (f = 1 ∧ k = 5) ∨ (f = 2 ∧ k = 6) ∨ (f = 2 ∧ k = 7)) (h : AtF0 prog mabi t ms f k) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact storeCtx_f0_at (i := 0) (r := 0#u8) (off := 104#i32) quiet plain P (by decide) h rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact storeCtx_f0_at (i := 0) (r := 1#u8) (off := 104#i32) quiet plain P (by decide) h rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact storeCtx_f0_at (i := 1) (r := 0#u8) (off := 112#i32) quiet plain P (by decide) h rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)

/-- **The compare site and its `Jcc Eq L`** (`test rax, rax; je`) at op `k` of `f`, the label at
`K`: the test is one quiet step, then the owned `Jcc`, taken or not as `r0` is 0. -/
theorem cmp_f0_at (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {t : EventState X86St W} {ms : State W} {f k K : Nat}
    (f3 : f < 3) (h : AtF0 prog mabi t ms f k)
    (hcmp : (opsF0 f)[k]? = some (.CmpRI 0#u8 0#i32))
    (hjcc : (opsF0 f)[k + 1]? = some (.Jcc .Eq 2#u32))
    (hlab : (opsF0 f)[K]? = some (.Label 2#u32))
    (hb : X86BytesAt codeF0 (addrF0 f k) F0SiteWitness.testRaxBytes)
    (inBody : addrF0 f k < 117) (noSite : costsF0 (addrF0 f k) = none)
    (hnext : addrF0 f (k + 1) = addrF0 f k + 3)
    (dep1 : depF0 f (k + 1) = depF0 f k) (dep2 : depF0 f (k + 1 + 1) = depF0 f (k + 1))
    (depK : depF0 f K = depF0 f (k + 1))
    (own1 : ownF0 f (k + 1) = true) (st2 : startF0 f (k + 1 + 1) = true)
    (stK : startF0 f K = true)
    (zone1 : noSiteIn (addrF0 f (k + 1)) (localEnd (addrF0 f) (k + 1)) = true)
    (body1 : localEnd (addrF0 f) (k + 1) ≤ 117)
    (mv2 : addrF0 f (k + 1 + 1) ≠ addrF0 f (k + 1)) (mvK : addrF0 f K ≠ addrF0 f (k + 1))
    (fst1 : firstF0 f (k + 1) = true) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  have hpc := h.pc P f3
  have hf := h.hf
  have hk := h.hk
  have fn := funcs_opsF0 P.funcs (f := ms.func) (by rw [hf, f0_functions_x86]; exact f3)
  obtain ⟨noExt, noRel⟩ := plain.2 t.cpu.pc (Or.inl (by rw [hpc]; exact inBody))
  refine cmpTest_plan quiet pcOfF0 h.running h.frames h.rel h.top h.facts fn
    (by rw [hf, hk]; exact hcmp) (by decide) (by rw [hpc]; exact hb) noExt noRel
    (by rw [hpc]; exact noSite) (by rw [hpc, hf, hk, P.addr_eq f3 fst1]; exact hnext)
    (by rw [hf, hk]; exact dep1) ?_
  intro y rel' top' facts'
  have pc1 : (cmpRIM ms.m 0#u8 0#i32).pc = k + 1 := by
    simp [cmpRIM, MState.adv, MState.setFlags, hk]
  have hop1 : (opsF0 f)[(cmpRIM ms.m 0#u8 0#i32).pc]? = some (.Jcc .Eq 2#u32) := by
    rw [pc1]; exact hjcc
  have cond : (cmpRIM ms.m 0#u8 0#i32).condition .Eq = some (decide (ms.m.regs 0 = 0)) := by
    simp [cmpRIM, MState.adv, MState.setFlags, MState.condition, cmpCond]
  have h1 : AtF0 prog mabi ⟨y, t.world⟩ { ms with m := cmpRIM ms.m 0#u8 0#i32 } f (k + 1) :=
    ⟨h.running, h.pending, h.frames, rel', top', facts', hf, pc1, fst1⟩
  by_cases hz : ms.m.regs 0 = 0
  · have mstep : MachStep (opsF0 f) (cmpRIM ms.m 0#u8 0#i32) ((cmpRIM ms.m 0#u8 0#i32).goto K) :=
      MachStep.jccTaken hop1 (by rw [cond, decide_eq_true hz]) hlab
    exact owned_f0 quiet plain P.funcs P.addr h1.running h1.pending h1.frames h1.rel h1.top h1.facts
      hf f3 mstep (by rw [pc1]; exact own1) stK (by rw [pc1]; exact zone1) (by rw [pc1]; exact body1)
      (by show addrF0 f K ≠ _; rw [pc1]; exact mvK)
      (by show depF0 f K = _; rw [pc1]; exact depK) (fun _ _ => rfl) rfl
  · have mstep : MachStep (opsF0 f) (cmpRIM ms.m 0#u8 0#i32) (cmpRIM ms.m 0#u8 0#i32).adv :=
      MachStep.jccNot hop1 (by rw [cond, decide_eq_false hz])
    exact owned_f0 quiet plain P.funcs P.addr h1.running h1.pending h1.frames h1.rel h1.top h1.facts
      hf f3 mstep (by rw [pc1]; exact own1)
      (by show startF0 f ((cmpRIM ms.m 0#u8 0#i32).pc + 1) = true; rw [pc1]; exact st2)
      (by rw [pc1]; exact zone1) (by rw [pc1]; exact body1)
      (by show addrF0 f ((cmpRIM ms.m 0#u8 0#i32).pc + 1) ≠ _; rw [pc1]; exact mv2)
      (by show depF0 f ((cmpRIM ms.m 0#u8 0#i32).pc + 1) = _; rw [pc1]; exact dep2)
      (fun _ _ => rfl) rfl

theorem cmp_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {t : EventState X86St W} {ms : State W} {f k : Nat}
    (hfk : (f = 1 ∧ k = 8) ∨ (f = 2 ∧ k = 10)) (h : AtF0 prog mabi t ms f k) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cmp_f0_at (K := 17) quiet plain P (by decide) h rfl rfl rfl (plain.bytes (bytesAt_of (by decide)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact cmp_f0_at (K := 21) quiet plain P (by decide) h rfl rfl rfl (plain.bytes (bytesAt_of (by decide)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **The return site** (`MovRI r0 19; FrameExit 8; Ret` as `jmp` to the shared stub at 356). -/
theorem retGroup_f0_at (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {t : EventState X86St W} {ms : State W} {f k : Nat} {d : BitVec 32}
    (f3 : f < 3) (hf12 : f = 1 ∨ f = 2) (h : AtF0 prog mabi t ms f k)
    (h0 : (opsF0 f)[k]? = some (.MovRI 0#u8 19#u64))
    (h1 : (opsF0 f)[k + 1]? = some (.FrameExit 8#u32)) (h2 : (opsF0 f)[k + 1 + 1]? = some .Ret)
    (up : depF0 f k = true)
    (hs : X86BytesAt codeF0 (addrF0 f k) (jmp32Bytes d))
    (ht : x86Target (addrF0 f k) 5 d = some 356)
    (inBody : addrF0 f k + 1 ≤ 117) (noSite : noSiteIn (addrF0 f k) (addrF0 f k + 1) = true) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  have hpc := h.pc P f3
  have fn := funcs_opsF0 P.funcs (f := ms.func) (by rw [h.hf, f0_functions_x86]; exact f3)
  refine retGroup_plan quiet pcOfF0 h.running h.pending h.frames h.rel h.top fn
    (by rw [h.hf, h.hk]; exact h0) ((h.op P f3 1).trans h1) ((h.op P f3 2).trans h2)
    (by decide) (by decide) (by rw [h.hf]; exact P.saved f hf12) (by rw [h.hf]; exact P.frame f hf12)
    (by rw [h.hf, h.hk]; exact up) P.entryRet (by rw [hpc]; exact hs) (by rw [hpc]; exact ht)
    (by rw [hpc]; exact zoneF0 plain inBody noSite) (plain.bytes (bytesAt_of (by decide)))
    (zoneStub plain (Or.inr ⟨le_refl _, le_refl _⟩) (by decide))

theorem retGroup_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {t : EventState X86St W} {ms : State W} {f k : Nat}
    (hfk : (f = 1 ∧ k = 18) ∨ (f = 2 ∧ k = 22)) (h : AtF0 prog mabi t ms f k) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact retGroup_f0_at (d := 0x12b#32) quiet plain P (by decide) (Or.inl rfl) h rfl rfl rfl
      (by decide) (plain.bytes (bytesAt_of (by decide))) (by decide) (by decide) (by decide)
  · exact retGroup_f0_at (d := 0xef#32) quiet plain P (by decide) (Or.inr rfl) h rfl rfl rfl
      (by decide) (plain.bytes (bytesAt_of (by decide))) (by decide) (by decide) (by decide)

/-- **`TailJmpInd r0` to `beamc_xret`** (`jmp rax`) at op `k` of `f`, given `r0` holds `beamc_xret`
(the block-start invariant `invF0`). -/
theorem xretTail_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {t : EventState X86St W} {ms : State W} {f k : Nat}
    (hfk : (f = 1 ∧ k = 11) ∨ (f = 2 ∧ k = 13)) (h : AtF0 prog mabi t ms f k)
    (hx : ms.m.regs 0 = prog.xret) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  have f3 : f < 3 := by omega
  have hpc := h.pc P f3
  have hop : prog.opAt ms.func ms.m.pc = some (.TailJmpInd 0#u8) := by
    have := h.op P f3 0; simp only [Nat.add_zero] at this; rw [this]
    rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have xr := P.xret
  refine xretTop_plan quiet pcOfF0 h.running h.pending h.frames h.rel h.top hop (by decide) hx
    (by rw [h.hf, h.hk]; rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) P.entryRet
    (bs := [0xFF#u8, 0xE0#u8])
    (by rw [hpc]; rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact plain.bytes (bytesAt_of (by decide)))
    (by decide)
    (by rw [hpc]; rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact zoneF0 plain (by decide) (by decide))
    (by rw [xr]; exact plain.bytes (bytesAt_of (by decide))) (by rw [xr]; exact plain.bytes (bytesAt_of (by decide)))
    (by rw [xr]; exact zoneStub plain (Or.inl ⟨le_refl _, by decide⟩) (by decide)) P.xoff

/-! ## The block-start invariant -/

/-- The ops between the apply call's return and the tail jump: the compare, its `Jcc`, the
`FrameExit` and the `TailJmpInd`. -/
def critF0 (f k : Nat) : Bool := (f == 1 && 8 ≤ k && k ≤ 11) || (f == 2 && 10 ≤ k && k ≤ 13)

/-- The `Jcc` after the compare. -/
def jccF0 (f k : Nat) : Bool := (f == 1 && k == 9) || (f == 2 && k == 11)

/-- The `FrameExit` and the `TailJmpInd` after the `Jcc`. -/
def tailF0 (f k : Nat) : Bool := (f == 1 && (k == 10 || k == 11)) || (f == 2 && (k == 12 || k == 13))

/-- **The block-start invariant of F0**: from the apply call's return to the tail jump, `r0` is
`beamc_xret` or 0 (a raised exception), the compare's flags are `r0` against 0, and past the
`Jcc` it is `beamc_xret`; no ghost frame returns into that stretch. -/
def invF0 (prog : Prog) (ms : State W) : Prop :=
  (∀ fr ∈ ms.frames, critF0 fr.func fr.retOp = false) ∧
  (critF0 ms.func ms.m.pc = true → ms.m.regs 0 = 0 ∨ ms.m.regs 0 = prog.xret) ∧
  (jccF0 ms.func ms.m.pc = true → ms.m.flags = some (ms.m.regs 0, 0)) ∧
  (tailF0 ms.func ms.m.pc = true → ms.m.regs 0 = prog.xret)

/-! ## The dispatch -/

theorem firsts1 : (stepsOf 1).map (fun st => st.first.val) =
    [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18] := by decide

theorem firsts2 : (stepsOf 2).map (fun st => st.first.val) =
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22] := by decide

theorem start_func {f k : Nat} (h : startF0 f k = true) : f < 3 := by
  by_contra hf
  have mem := start_mem h
  have : stepsOf f = [] := by
    unfold stepsOf
    rw [List.getElem?_eq_none (by
      show stepsF0.val.length ≤ f
      have : stepsF0.val.length = 3 := by decide
      omega)]
    rfl
  rw [this] at mem
  simp at mem

/-- What the dispatch leaves to the yield sites and the apply call. -/
structure SitesF0 (codeF0 : List Std.U8) (relocs : List Reloc) (abi : EventABI X86St W) (runtime : Runtime W)
    (mabi : Abi) (prog : Prog) (tbl : AbiTable W) (ret : Nat) : Prop where
  yield1 : ∀ {t : EventState X86St W} {ms : State W}, AtF0 prog mabi t ms 1 14 →
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms
  cold2 : ∀ {t : EventState X86St W} {ms : State W}, AtF0 prog mabi t ms 2 16 →
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms
  apply : ∀ {t : EventState X86St W} {ms : State W} {f k : Nat},
    (f = 1 ∧ k = 6) ∨ (f = 2 ∧ k = 8) → AtF0 prog mabi t ms f k →
    Guard Arch.x86 mabi prog tbl ms → PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms

/-- **The running blocks of F0 at a non-label op.** -/
theorem other_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) (S : SitesF0 codeF0 relocs abi runtime mabi prog tbl ret)
    {t : EventState X86St W} {ms : State W} (running : ms.outcome = .running)
    (pending : ms.proc.pendingExit = none) (frames : ms.frames = [])
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu) (top : TopRet mabi depF0 prog ms)
    (facts : TopFacts depF0 prog ms) (starts : startF0 ms.func ms.m.pc = true)
    (inv : invF0 prog ms) (guard : Guard Arch.x86 mabi prog tbl ms)
    (nonLabel : ∀ l, prog.opAt ms.func ms.m.pc ≠ some (.Label l)) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  have f3 := start_func starts
  have mem := start_mem starts
  have A : ∀ {f k}, ms.func = f → ms.m.pc = k → AtF0 prog mabi t ms f k :=
    fun hf hk => ⟨running, pending, frames, rel, top, facts, hf, hk,
      first_of_start (by rw [← hf, ← hk]; exact starts)⟩
  have noLab : ∀ {f k : Nat} {l : Std.U32}, f < 3 → ms.func = f → ms.m.pc = k →
      (opsF0 f)[k]? = some (.Label l) → False := fun f3 hf hk hl =>
    nonLabel _ (by rw [hf, hk, opAt_f0 P.funcs f3]; exact hl)
  have noStart : ∀ {f k : Nat}, ms.func = f → ms.m.pc = k → startF0 f k = false → False :=
    fun hf hk h => by rw [hf, hk] at starts; rw [h] at starts; cases starts
  have : ms.func = 0 ∨ ms.func = 1 ∨ ms.func = 2 := by omega
  rcases this with hf | hf | hf
  · exact plan_fn0 quiet plain P.funcs P.addr P.entryRet running pending frames rel top facts hf
      (by rw [← hf]; exact starts)
  · rw [hf, firsts1] at mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
    · exact frameEnter_f0 quiet plain P (Or.inl rfl) (A hf hk)
    · exact reds_f0 quiet plain P (Or.inl ⟨rfl, rfl⟩) (A hf hk)
    · exact (noStart hf hk (by decide)).elim
    · exact (noLab (by decide) hf hk (l := 6#u32) rfl).elim
    · exact movRI_f0 quiet plain P (Or.inl ⟨rfl, rfl⟩) (A hf hk)
    · exact storeCtx_f0 quiet plain P (Or.inl ⟨rfl, rfl⟩) (A hf hk)
    · exact S.apply (Or.inl ⟨rfl, rfl⟩) (A hf hk) guard
    · exact cmp_f0 quiet plain P (Or.inl ⟨rfl, rfl⟩) (A hf hk)
    · exact (noStart hf hk (by decide)).elim
    · exact frameExit_f0 quiet plain P (Or.inl ⟨rfl, rfl⟩) (A hf hk)
    · exact xretTail_f0 quiet plain P (Or.inl ⟨rfl, rfl⟩) (A hf hk)
        (inv.2.2.2 (by rw [hf, hk]; decide))
    · exact trap_f0 quiet plain P (Or.inl ⟨rfl, rfl⟩) (A hf hk)
    · exact (noLab (by decide) hf hk (l := 5#u32) rfl).elim
    · exact S.yield1 (A hf hk)
    · exact jmpBack_f0 quiet plain P (Or.inl ⟨rfl, rfl⟩) (A hf hk)
    · exact (noLab (by decide) hf hk (l := 2#u32) rfl).elim
    · exact retGroup_f0 quiet plain P (Or.inl ⟨rfl, rfl⟩) (A hf hk)
  · rw [hf, firsts2] at mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk | hk |
      hk | hk | hk | hk
    · exact frameEnter_f0 quiet plain P (Or.inr rfl) (A hf hk)
    · exact movRR_f0 quiet plain P (A hf hk)
    · exact reds_f0 quiet plain P (Or.inr ⟨rfl, rfl⟩) (A hf hk)
    · exact (noStart hf hk (by decide)).elim
    · exact (noLab (by decide) hf hk (l := 6#u32) rfl).elim
    · exact movRI_f0 quiet plain P (Or.inr ⟨rfl, rfl⟩) (A hf hk)
    · exact storeCtx_f0 quiet plain P (Or.inr (Or.inl ⟨rfl, rfl⟩)) (A hf hk)
    · exact storeCtx_f0 quiet plain P (Or.inr (Or.inr ⟨rfl, rfl⟩)) (A hf hk)
    · exact S.apply (Or.inr ⟨rfl, rfl⟩) (A hf hk) guard
    · exact cmp_f0 quiet plain P (Or.inr ⟨rfl, rfl⟩) (A hf hk)
    · exact (noStart hf hk (by decide)).elim
    · exact frameExit_f0 quiet plain P (Or.inr ⟨rfl, rfl⟩) (A hf hk)
    · exact xretTail_f0 quiet plain P (Or.inr ⟨rfl, rfl⟩) (A hf hk)
        (inv.2.2.2 (by rw [hf, hk]; decide))
    · exact trap_f0 quiet plain P (Or.inr ⟨rfl, rfl⟩) (A hf hk)
    · exact (noLab (by decide) hf hk (l := 5#u32) rfl).elim
    · exact S.cold2 (A hf hk)
    · exact load_f0 quiet plain P (A hf hk)
    · exact jmpBack_f0 quiet plain P (Or.inr ⟨rfl, rfl⟩) (A hf hk)
    · exact (noLab (by decide) hf hk (l := 2#u32) rfl).elim
    · exact retGroup_f0 quiet plain P (Or.inr ⟨rfl, rfl⟩) (A hf hk)

/-! ## The invariant is closed under `MachEvStep` -/

theorem crit_of_jcc {f k : Nat} (h : jccF0 f k = true) : critF0 f k = true := by
  unfold jccF0 at h; unfold critF0
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  omega

theorem crit_of_tail {f k : Nat} (h : tailF0 f k = true) : critF0 f k = true := by
  unfold tailF0 at h; unfold critF0
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  omega

theorem crit_succ {f k : Nat} (h : critF0 f (k + 1) = true) :
    (f = 1 ∧ 7 ≤ k ∧ k ≤ 10) ∨ (f = 2 ∧ 9 ≤ k ∧ k ≤ 12) := by
  unfold critF0 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  omega

theorem crit_zero (f : Nat) : critF0 f 0 = false := by
  unfold critF0; simp

/-- No label of F0 lies in the stretch. -/
theorem crit_label {f k : Nat} {l : Std.U32} (f3 : f < 3) (h : LabelAt (opsF0 f) l k) :
    critF0 f k = false := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  have key : ∀ f, f < 3 → ∀ k, k < (opsF0 f).length →
      isLabelOp (opsF0 f)[k]? = true → critF0 f k = false := by decide
  exact key f f3 k lt (by unfold LabelAt at h; rw [h]; rfl)

/-- An op `MachStep` has no step at. -/
theorem machStep_nonLocal {ops : List mach.MachOp} {m m' : MState} {op : mach.MachOp}
    (h : MachStep ops m m') (hop : ops[m.pc]? = some op) (nl : nonLocalOp op = true) : False := by
  cases h <;> (try simp_all [nonLocalOp]) <;> (subst_vars; simp [nonLocalOp] at nl)

theorem shift_pc' (m : MState) (op : mach.ShiftOp) (d n : Nat) (amt : Std.U8) :
    (m.shift op d n amt).pc = m.pc := by
  unfold MState.shift; dsimp only; split <;> simp [MState.set, MState.setFlags]

theorem floatNeg_pc' (m : MState) (d s : Nat) : (m.floatNeg d s).pc = m.pc := by
  unfold MState.floatNeg; dsimp only; split <;> simp [MState.set]

/-- A local step goes to the next op or to a label. -/
theorem machStep_land {ops : List mach.MachOp} {m m' : MState} (h : MachStep ops m m') :
    m'.pc = m.pc + 1 ∨ ∃ l, LabelAt ops l m'.pc := by
  cases h
  all_goals first
    | exact Or.inr ⟨_, ‹LabelAt _ _ _›⟩
    | exact Or.inl rfl
    | (left; simp only [MState.adv, MState.alu_pc, shift_pc', floatNeg_pc']; done)

theorem machStep_cmpRI {ops : List mach.MachOp} {m m' : MState} {a : Std.U8} {imm : Std.I32}
    (h : MachStep ops m m') (hop : ops[m.pc]? = some (.CmpRI a imm)) :
    m' = (m.setFlags (some (m.regs a.val, imm.bv.signExtend 64))).adv := by
  cases h
  all_goals first
    | (exfalso; simp_all; done)
    | (rename_i hop' _; rw [hop] at hop'; injection hop' with e; injection e with e1 e2
       subst e1 e2; rfl)

theorem machStep_jcc {ops : List mach.MachOp} {m m' : MState} {c : mach.Cond} {l : Std.U32}
    (h : MachStep ops m m') (hop : ops[m.pc]? = some (.Jcc c l)) :
    (∃ k, LabelAt ops l k ∧ m' = m.goto k) ∨ (m.condition c = some false ∧ m' = m.adv) := by
  cases h
  all_goals first
    | (exfalso; simp_all; done)
    | (rename_i hop' _ hl; rw [hop] at hop'; injection hop' with e; injection e with e1 e2
       subst e1 e2; exact Or.inl ⟨_, hl, rfl⟩)
    | (rename_i hop' hc; rw [hop] at hop'; injection hop' with e; injection e with e1 e2
       subst e1 e2; exact Or.inr ⟨hc, rfl⟩)

/-- **A local step keeps the stretch facts.** -/
theorem local_keeps {f : Nat} {m m' : MState} (f3 : f < 3) (xr : BitVec 64)
    (mstep : MachStep (opsF0 f) m m')
    (c : critF0 f m.pc = true → m.regs 0 = 0 ∨ m.regs 0 = xr)
    (j : jccF0 f m.pc = true → m.flags = some (m.regs 0, 0)) :
    (critF0 f m'.pc = true → m'.regs 0 = 0 ∨ m'.regs 0 = xr) ∧
    (jccF0 f m'.pc = true → m'.flags = some (m'.regs 0, 0)) ∧
    (tailF0 f m'.pc = true → m'.regs 0 = xr) := by
  have none_of : critF0 f m'.pc = false →
      (critF0 f m'.pc = true → m'.regs 0 = 0 ∨ m'.regs 0 = xr) ∧
      (jccF0 f m'.pc = true → m'.flags = some (m'.regs 0, 0)) ∧
      (tailF0 f m'.pc = true → m'.regs 0 = xr) := by
    intro out
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [out] at h; cases h
    · rw [crit_of_jcc h] at out; cases out
    · rw [crit_of_tail h] at out; cases out
  by_cases hcmp : (f = 1 ∧ m.pc = 8) ∨ (f = 2 ∧ m.pc = 10)
  · have hop : (opsF0 f)[m.pc]? = some (.CmpRI 0#u8 0#i32) := by
      rcases hcmp with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> rfl
    have cr : critF0 f m.pc = true := by rcases hcmp with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> rfl
    rw [machStep_cmpRI mstep hop]
    refine ⟨fun _ => c cr, fun _ => rfl, fun ht => ?_⟩
    exfalso
    change tailF0 f (m.pc + 1) = true at ht
    rcases hcmp with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] at ht <;> revert ht <;> decide
  by_cases hjc : (f = 1 ∧ m.pc = 9) ∨ (f = 2 ∧ m.pc = 11)
  · have hop : (opsF0 f)[m.pc]? = some (.Jcc .Eq 2#u32) := by
      rcases hjc with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> rfl
    have cr : critF0 f m.pc = true := by rcases hjc with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> rfl
    have jj : jccF0 f m.pc = true := by rcases hjc with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;> rfl
    have fl := j jj
    rcases machStep_jcc mstep hop with ⟨k, hl, rfl⟩ | ⟨hcond, rfl⟩
    · exact none_of (crit_label f3 hl)
    · have hne : m.regs 0 ≠ 0 := by
        rw [MState.condition_of_flags m .Eq (by intro h; cases h) fl] at hcond
        simpa [cmpCond] using hcond
      have rx : m.regs 0 = xr := by rcases c cr with h | h; exact absurd h hne; exact h
      refine ⟨fun _ => Or.inr rx, fun hj' => ?_, fun _ => rx⟩
      exfalso
      change jccF0 f (m.pc + 1) = true at hj'
      rcases hjc with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] at hj' <;> revert hj' <;> decide
  -- every other local op lands outside the stretch
  apply none_of
  rcases machStep_land mstep with hpc | ⟨l, hl⟩
  · rw [hpc]
    cases hc : critF0 f (m.pc + 1)
    · rfl
    · exfalso
      rcases crit_succ hc with ⟨rfl, lo, hi⟩ | ⟨rfl, lo, hi⟩
      · have : m.pc = 7 ∨ m.pc = 10 := by omega
        rcases this with h | h
        · exact machStep_nonLocal mstep (by rw [h]; rfl) rfl
        · exact machStep_nonLocal mstep (by rw [h]; rfl) rfl
      · have : m.pc = 9 ∨ m.pc = 12 := by omega
        rcases this with h | h
        · exact machStep_nonLocal mstep (by rw [h]; rfl) rfl
        · exact machStep_nonLocal mstep (by rw [h]; rfl) rfl
  · exact crit_label f3 hl

/-! ## `invF0` is closed under `MachEvStep` -/

/-- The table of F0's runtime rows (`abiTable`): every `CallFunc` of F0 calls the apply thunk,
and no export is reachable through it (F0 applies only builtins). -/
structure TblF0 (tbl : AbiTable W) (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : Prop where
  table : tbl = abiTable (W := W) Arch.x86 thunkOf unpack exportOf
  apply : ∀ {f k : Nat} {g sp : Std.U32}, f < 3 → (opsF0 f)[k]? = some (.CallFunc g sp) →
    thunkOf g.val = some .applyMfaPacked
  noExport : ∀ a b c, exportOf a b c = none

/-- Where a runtime call or a frame op lands relative to the stretch. -/
def landOk (f k : Nat) : Bool :=
  match (opsF0 f)[k]? with
  | some (.CallRt _ _) => !critF0 f (k + 1)
  | some (.GrowStack _) => !critF0 f (k + 1)
  | some (.CallFunc _ _) => !jccF0 f (k + 1) && !tailF0 f (k + 1)
  | some (.FrameEnter _) => !critF0 f (k + 1)
  | some (.FrameExit fr) =>
    !critF0 f (k + 1) || (fr.val != 0 && tailF0 f k && tailF0 f (k + 1) && !jccF0 f (k + 1))
  | _ => true

theorem landOk_all : ∀ f, f < 3 → ∀ k, k < (opsF0 f).length → landOk f k = true := by decide

theorem landOk_of {f : Nat} (f3 : f < 3) (k : Nat) : landOk f k = true := by
  by_cases hk : k < (opsF0 f).length
  · exact landOk_all f f3 k hk
  · unfold landOk; rw [List.getElem?_eq_none (by omega)]

theorem func_lt_of (P : ProgF0 mabi prog ret) {f : Nat} {ops : List mach.MachOp}
    (h : prog.funcs[f]? = some ops) : f < 3 := by
  have := (List.getElem?_eq_some_iff.mp h).1
  rw [P.funcs, List.length_map, f0_functions_x86] at this
  exact this

theorem func_lt_opAt (P : ProgF0 mabi prog ret) {f k : Nat} {op : mach.MachOp}
    (h : prog.opAt f k = some op) : f < 3 := by
  unfold Prog.opAt at h
  cases hf : prog.funcs[f]? with
  | none => simp [hf] at h
  | some ops => exact func_lt_of P hf

theorem abiTable_resumes (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) (c : Callee) :
    ((abiTable (W := W) Arch.x86 thunkOf unpack exportOf).row c).resumes = .next := by
  cases c with
  | rt sym => cases sym <;> rfl
  | thunk k => cases k <;> rfl
  | grow => rfl

theorem calleeAt_cases {tbl : AbiTable W} {f pc : Nat} {c : Callee}
    (h : tbl.calleeAt prog f pc = some c) :
    (∃ sym x, prog.opAt f pc = some (.CallRt sym x)) ∨ (∃ x, prog.opAt f pc = some (.GrowStack x)) ∨
    (∃ g sp k, prog.opAt f pc = some (.CallFunc g sp) ∧ tbl.thunkOf g.val = some k ∧
      c = .thunk k) := by
  unfold AbiTable.calleeAt at h
  split at h
  · next sym x hop => exact Or.inl ⟨sym, x, hop⟩
  · next x hop => exact Or.inr (Or.inl ⟨x, hop⟩)
  · next g sp hop =>
    cases hk : tbl.thunkOf g.val with
    | none => simp [hk] at h
    | some k =>
      simp [hk] at h
      exact Or.inr (Or.inr ⟨g, sp, k, hop, hk, h.symm⟩)
  · cases h

/-- Outside the stretch, only the frames clause is left. -/
theorem invF0_of_out {s : State W} (fr : ∀ x ∈ s.frames, critF0 x.func x.retOp = false)
    (out : critF0 s.func s.m.pc = false) : invF0 prog s := by
  refine ⟨fr, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [out] at h; cases h
  · rw [crit_of_jcc h] at out; cases out
  · rw [crit_of_tail h] at out; cases out

/-- **`invF0` is closed under `MachEvStep`.** -/
theorem invF0_closed (P : ProgF0 mabi prog ret) {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (T : TblF0 (W := W) tbl thunkOf unpack exportOf) {a : State W} {tr : Trace} {b : State W}
    (ha : invF0 prog a) (step : MachEvStep Arch.x86 mabi prog tbl runtime a tr b) :
    invF0 prog b := by
  obtain ⟨htbl, happ, hexp⟩ := T
  subst htbl
  obtain ⟨hfr, hc, hj, ht⟩ := ha
  cases step with
  | @localOp ops m' run hfn mstep =>
    have f3 := func_lt_of P hfn
    rw [funcs_opsF0 P.funcs (by rw [f0_functions_x86]; exact f3)] at hfn
    obtain rfl := Option.some.inj hfn
    obtain ⟨c', j', t'⟩ := local_keeps f3 prog.xret mstep hc hj
    exact ⟨hfr, c', j', t'⟩
  | @rtCall c tr' s' run hcal ok sat =>
    unfold RowSat at sat
    obtain ⟨h1, -, -, -, -, -, -, -, -, -, -, -, -, -, w₁, hsem, -⟩ := sat
    rw [abiTable_resumes] at h1
    obtain ⟨hpc, hfn, hfrs, -, -⟩ := h1
    have fr' : ∀ x ∈ b.frames, critF0 x.func x.retOp = false := by rw [hfrs]; exact hfr
    rcases calleeAt_cases hcal with ⟨sym, x, hop⟩ | ⟨x, hop⟩ | ⟨g, sp, k, hop, hk, rfl⟩
    · have f3 := func_lt_opAt P hop
      have hland := landOk_of f3 a.m.pc
      rw [opAt_f0 P.funcs f3] at hop
      unfold landOk at hland; rw [hop] at hland
      simp only [Bool.not_eq_true'] at hland
      exact invF0_of_out fr' (by rw [hfn, hpc]; exact hland)
    · have f3 := func_lt_opAt P hop
      have hland := landOk_of f3 a.m.pc
      rw [opAt_f0 P.funcs f3] at hop
      unfold landOk at hland; rw [hop] at hland
      simp only [Bool.not_eq_true'] at hland
      exact invF0_of_out fr' (by rw [hfn, hpc]; exact hland)
    · have f3 := func_lt_opAt P hop
      have hland := landOk_of f3 a.m.pc
      rw [opAt_f0 P.funcs f3] at hop
      have ka : k = .applyMfaPacked := by
        have := happ f3 hop
        rw [show (abiTable (W := W) Arch.x86 thunkOf unpack exportOf).thunkOf g.val
          = thunkOf g.val from rfl, this] at hk
        exact (Option.some.inj hk).symm
      subst ka
      unfold landOk at hland; rw [hop] at hland
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hland
      obtain ⟨hj1, ht1⟩ := hland
      obtain ⟨ma, fa, ar, -, -, hm⟩ := hsem
      rw [hexp] at hm
      obtain ⟨-, vals, outcome, -, -, -, hout⟩ := hm
      have r0 : b.m.regs 0 = 0 ∨ b.m.regs 0 = prog.xret := by
        cases outcome with
        | returned v => exact Or.inr hout.1
        | raised e => exact Or.inl hout.1
      refine ⟨fr', fun _ => r0, fun h => ?_, fun h => ?_⟩
      · rw [hfn, hpc, hj1] at h; cases h
      · rw [hfn, hpc, ht1] at h; cases h
  | @callFunc f sp m' run hop hthunk flt hpost =>
    exfalso
    have f3 := func_lt_opAt P hop
    rw [opAt_f0 P.funcs f3] at hop
    have := happ f3 hop
    exact absurd ((show thunkOf f.val = none from hthunk).symm.trans this) (by simp)
  | @callInd r sp f m' run hop hfa flt hpost =>
    rw [P.funcAt] at hfa; cases hfa
  | @ret fr rest m' run hop hfrs hsp hra hpost =>
    obtain ⟨-, -, -, hpc, -⟩ := hpost
    have hmem : fr ∈ a.frames := by rw [hfrs]; simp
    exact invF0_of_out (fun x hx => hfr x (by rw [hfrs]; exact List.mem_cons_of_mem _ hx))
      (by show critF0 fr.func m'.pc = false; rw [hpc]; exact hfr fr hmem)
  | @retTop run hop hfrs hra => exact ⟨hfr, hc, hj, ht⟩
  | @tailFunc f m' run hop hthunk flt hpost =>
    obtain ⟨-, -, hpc, -⟩ := hpost
    exact invF0_of_out hfr (by show critF0 f.val m'.pc = false; rw [hpc]; exact crit_zero _)
  | @tailInd r f m' run hop hfa flt hpost =>
    rw [P.funcAt] at hfa; cases hfa
  | @xret r fr rest m' run hop hx hfrs hsp hra hpost =>
    obtain ⟨-, -, -, hpc, -⟩ := hpost
    have hmem : fr ∈ a.frames := by rw [hfrs]; simp
    exact invF0_of_out (fun x hx => hfr x (by rw [hfrs]; exact List.mem_cons_of_mem _ hx))
      (by show critF0 fr.func m'.pc = false; rw [hpc]; exact hfr fr hmem)
  | @xretTop r run hop hx hfrs hra => exact ⟨hfr, hc, hj, ht⟩
  | @frameNop frame run hop hz =>
    have f3 : a.func < 3 := by rcases hop with h | h <;> exact func_lt_opAt P h
    have hland := landOk_of f3 a.m.pc
    unfold landOk at hland
    rcases hop with hop | hop <;> rw [opAt_f0 P.funcs f3] at hop <;> rw [hop] at hland <;>
      simp only [hz, bne_self_eq_false, Bool.false_and, Bool.or_false, Bool.not_eq_true'] at hland <;>
      exact invF0_of_out hfr hland
  | @frameEnter frame m' run hop hz hpost =>
    obtain ⟨-, -, -, -, -, hpc, -⟩ := hpost
    have f3 := func_lt_opAt P hop
    have hland := landOk_of f3 a.m.pc
    rw [opAt_f0 P.funcs f3] at hop
    unfold landOk at hland; rw [hop] at hland
    simp only [Bool.not_eq_true'] at hland
    exact invF0_of_out hfr (by show critF0 a.func m'.pc = false; rw [hpc]; exact hland)
  | @frameExit frame m' run hop hz hpost =>
    obtain ⟨-, -, -, hregs, -, hpc, -⟩ := hpost
    have f3 := func_lt_opAt P hop
    have hland := landOk_of f3 a.m.pc
    rw [opAt_f0 P.funcs f3] at hop
    unfold landOk at hland; rw [hop] at hland
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hland
    rcases hland with out | ⟨⟨⟨-, tk⟩, tk1⟩, jk1⟩
    · exact invF0_of_out hfr (by show critF0 a.func m'.pc = false; rw [hpc]; exact out)
    · have f12 : a.func = 1 ∨ a.func = 2 := by
        unfold tailF0 at tk
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at tk
        omega
      have r0 : m'.regs 0 = prog.xret := by
        rw [hregs 0 (by decide) (by rw [P.saved _ f12]; simp)
          (fun lr slot h => by simp [Arch.x86] at h)]
        exact ht tk
      refine ⟨hfr, fun _ => Or.inr r0, fun h => ?_, fun _ => r0⟩
      exfalso
      change jccF0 a.func m'.pc = true at h
      rw [hpc, jk1] at h; cases h
  | @trap run hop => exact ⟨hfr, hc, hj, ht⟩

/-! ## The yield sites -/

/-- **A yield site of F0** (`MovRR rdi, r15; CallRt Yield` after the frame copies `cs`, as `call`
to the cold stub `stub`: copies to `q`, then the shared yield tail at 346 with its `jmp` to
`beamrt_yield_thunk` relocated at 350). -/
theorem yieldSite_f0_at (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : tbl = abiTable (W := W) Arch.x86 thunkOf unpack exportOf)
    (yrel : RelocAtX86 relocs 350 "beamrt_yield_thunk")
    (thunk : ThunkReturnX86 codeF0 relocs abi runtime (x86RedsBackend codeF0) costsF0
      (yieldClass mabi prog runtime tbl))
    (kill : YieldKillEnd abi runtime mabi prog tbl)
    {t : EventState X86St W} {ms : State W} {f k : Nat} {cs : List (Std.U8 × Std.I32)}
    {d : BitVec 32} {stub : Nat} {roots : List FLoc}
    (f12 : f = 1 ∨ f = 2) (h : AtF0 prog mabi t ms f k)
    (hstores : StoresAt (opsF0 f) k cs)
    (hi : (opsF0 f)[k + cs.length]? = some (.MovRR 7#u8 15#u8))
    (hcall : (opsF0 f)[k + cs.length + 1]? = some (.CallRt .Yield 0#u32))
    (hslots : ∀ c ∈ cs, c.1.val < 16 ∧ c.1.val ≠ 4 ∧ (c.2.bv.signExtend 64).toNat + 8 ≤ 8)
    (hd : depF0 f k = true) (hdN : depF0 f (k + cs.length) = true)
    (hdN2 : depF0 f (k + cs.length + 2) = true)
    (hsN2 : startF0 f (k + cs.length + 2) = true)
    (hs : X86BytesAt codeF0 (addrF0 f k) (call32Bytes d))
    (ht : x86Target (addrF0 f k) 5 d = some stub)
    (inBody : addrF0 f k + 1 ≤ 117) (noSite : noSiteIn (addrF0 f k) (addrF0 f k + 1) = true)
    (copies : X86CopiesAt codeF0 relocs costsF0 stub cs 346)
    (next : addrF0 f (k + cs.length + 2) = addrF0 f k + 5)
    (hroots : prog.stackRoots f (k + cs.length + 2) = some roots)
    (fit : ∀ o, FLoc.slot o ∈ roots → o = 0) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms := by
  have f3 : f < 3 := by omega
  have hpc := h.pc P f3
  have fn := funcs_opsF0 P.funcs (f := ms.func) (by rw [h.hf, f0_functions_x86]; exact f3)
  obtain ⟨b, hb, blo, bhi, bsp⟩ := h.top
  obtain ⟨henv, hent, halign⟩ := h.facts
  have hdm : depF0 ms.func ms.m.pc = true := by rw [h.hf, h.hk]; exact hd
  have fs : prog.frameSize ms.func = 8 := by rw [h.hf]; exact P.frame f f12
  have guard : mabi.stackGuard = 18560 := by rw [P.real]; rfl
  have bsp0 := bsp
  rw [hdm, fs] at bsp
  simp only [↓reduceIte] at bsp
  rw [guard] at blo
  have hlt := ms.stackTop.isLt
  have spN : (ms.m.regs 4).toNat + 8 = b.toNat := by
    rw [bsp, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp; omega
  have hlo : ms.stackLo.toNat + 8 ≤ (ms.m.regs 4).toNat := by omega
  have pcN : (storesM ms.m cs).pc = ms.m.pc + cs.length := storesM_pc _ _
  have regsN : (storesM ms.m cs).regs = ms.m.regs := storesM_regs _ _
  have msnPc : ({ ms with m := storesM ms.m cs } : State W).m.pc = k + cs.length := by
    show (storesM ms.m cs).pc = _; rw [pcN, h.hk]
  have sp' : (((storesM ms.m cs).set 7 ((storesM ms.m cs).regs 15)).adv).regs 4 = ms.m.regs 4 := by
    simp [MState.adv, MState.set, Function.update, regsN]
  refine coldYield_plan (cs := cs) (stub := stub) (q := 346) (d := d) (d2 := 0#32) (sym := 0#u32)
    quiet pcOfF0 htbl rfl h.running h.pending h.frames h.rel ⟨b, hb, ?_, bhi, bsp0⟩ fn
    (by rw [h.hf, h.hk]; exact hstores) (by rw [msnPc, h.hf]; exact hi)
    (by rw [msnPc, h.hf]; exact hcall)
    (by rw [fs]; exact hslots) (by rw [fs]; decide) (by rw [fs, guard]; decide)
    (Or.inr hdm) (by rw [msnPc, h.hf, h.hk, hd, hdN])
    (by rw [hpc]; exact hs) (by rw [hpc]; exact ht) (by rw [hpc]; exact zoneF0 plain inBody noSite)
    copies (plain.bytes (bytesAt_of (by decide)))
    (zoneStub plain (Or.inl ⟨by decide, by decide⟩) (by decide)) (by decide) yrel
    (by rw [hpc]; omega) thunk kill henv hlo halign (Or.inl (hent hdm)) ?_ ?_ ?_
    (by rw [msnPc, hpc, h.hf, P.addr_eq f3 (first_of_start hsN2)]; exact next)
    (by rw [msnPc, h.hf, hdN2, hdN]) (by rw [msnPc, h.hf]; exact hsN2) ⟨henv, hent, halign⟩ ?_
  · rw [guard]; omega
  · refine ⟨?_, fun fr hfr => ?_⟩
    · show (prog.stackRoots ms.func ((storesM ms.m cs).pc + 2)).isSome = true
      rw [pcN, h.hf, h.hk, hroots]; rfl
    · have : fr ∈ ms.frames := hfr
      rw [h.frames] at this; cases this
  · refine yield_hroots _ _ (ms.m.regs 4) sp' h.frames (fun o ho => ?_)
    have ho' : FLoc.slot o ∈ (prog.stackRoots ms.func ((storesM ms.m cs).pc + 1 + 1)).getD [] := ho
    rw [pcN, h.hf, h.hk, show k + cs.length + 1 + 1 = k + cs.length + 2 by omega, hroots] at ho'
    obtain rfl := fit o ho'
    refine ⟨show ms.stackLo.toNat ≤ (ms.m.regs 4).toNat + 0 by omega,
      show (ms.m.regs 4).toNat + 0 + 8 ≤ ms.stackTop.toNat by omega, by simpa using halign⟩
  · have := ctxAt_disj (W := W) (mabi := abiReal) { ms with m := storesM ms.m cs }
      abiOk_real.apart abiOk_real.small
    rw [P.real]; exact this
  · refine yield_bootSafe (dep := depF0) _ b (fun g hg => (h.rel.sep.2.2 g hg).2.2) h.frames
      (show ms.stackLo.toNat + prog.frameSize ms.func ≤ b.toNat by rw [fs]; omega) bhi
      ?_ (show ms.stackLo.toNat + 8 ≤ ((storesM ms.m cs).regs 4).toNat by rw [regsN]; exact hlo)
      (fun o ho => ?_)
    · show (storesM ms.m cs).regs 4 = if depF0 ms.func (storesM ms.m cs).pc then _ else _
      rw [regsN, pcN, h.hf, h.hk, hdN, bsp, ← h.hf, fs]; rfl
    · have ho' : FLoc.slot o ∈ (prog.stackRoots ms.func ((storesM ms.m cs).pc + 1 + 1)).getD [] := ho
      rw [pcN, h.hf, h.hk, show k + cs.length + 1 + 1 = k + cs.length + 2 by omega, hroots] at ho'
      obtain rfl := fit o ho'
      refine ⟨?_, by rw [fs]⟩
      show depF0 ms.func (storesM ms.m cs).pc = true
      rw [pcN, h.hf, h.hk]; exact hdN

/-- The yield site of `module_info/0` (op 14, no frame copies, `call 346`). -/
theorem yield1_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : tbl = abiTable (W := W) Arch.x86 thunkOf unpack exportOf)
    (yrel : RelocAtX86 relocs 350 "beamrt_yield_thunk")
    (thunk : ThunkReturnX86 codeF0 relocs abi runtime (x86RedsBackend codeF0) costsF0
      (yieldClass mabi prog runtime tbl))
    (kill : YieldKillEnd abi runtime mabi prog tbl)
    {t : EventState X86St W} {ms : State W} (h : AtF0 prog mabi t ms 1 14) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms :=
  yieldSite_f0_at (cs := []) (d := 0x128#32) (stub := 346) (roots := []) quiet plain P htbl yrel
    thunk kill (Or.inl rfl) h trivial rfl rfl (by simp) (by decide) (by decide) (by decide)
    (by decide) (plain.bytes (bytesAt_of (by decide))) (by decide) (by decide) (by decide) rfl (by decide)
    P.roots1 (by simp)

/-- The cold yield site of `module_info/1` (op 16: `Store r0, [rsp + 0]`, then the yield; `call`
to the frame-copy stub at 341, `mov [rsp + 8], rax`, then the shared tail at 346). -/
theorem cold2_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : tbl = abiTable (W := W) Arch.x86 thunkOf unpack exportOf)
    (yrel : RelocAtX86 relocs 350 "beamrt_yield_thunk")
    (thunk : ThunkReturnX86 codeF0 relocs abi runtime (x86RedsBackend codeF0) costsF0
      (yieldClass mabi prog runtime tbl))
    (kill : YieldKillEnd abi runtime mabi prog tbl)
    {t : EventState X86St W} {ms : State W} (h : AtF0 prog mabi t ms 2 16) :
    PlanF0 codeF0 relocs abi runtime mabi prog tbl ret t ms :=
  yieldSite_f0_at (cs := [(0#u8, 0#i32)]) (d := 0xeb#32) (stub := 341) (roots := [.slot 0]) quiet
    plain P htbl yrel thunk kill (Or.inr rfl) h ⟨rfl, trivial⟩ rfl rfl
    (by intro c hc; simp at hc; subst hc; decide) (by decide) (by decide) (by decide)
    (by decide) (plain.bytes (bytesAt_of (by decide))) (by decide) (by decide) (by decide)
    ⟨[0x48#u8, 0x89#u8, 0x44#u8, 0x24#u8, 0x08#u8], 8#32, plain.bytes (bytesAt_of (by decide)), by decide,
      by decide, zoneStub plain (Or.inl ⟨by decide, by decide⟩) (by decide), rfl⟩
    (by decide) P.roots2 (by simp)

/-! ## The assembly -/

/-- Whether an op is a runtime call (has a `calleeAt`). -/
def isCallOp : Option mach.MachOp → Bool
  | some (.CallRt _ _) => true
  | some (.GrowStack _) => true
  | some (.CallFunc _ _) => true
  | _ => false

/-- A label's block is the next op's: same address, same depth, a block start, not a call. -/
theorem label_facts : ∀ f, f < 3 → ∀ pc, pc < (opsF0 f).length → isLabelOp (opsF0 f)[pc]? = true →
    addrF0 f (pc + 1) = addrF0 f pc ∧ depF0 f (pc + 1) = depF0 f pc ∧
    (startF0 f pc = true → startF0 f (pc + 1) = true) ∧ isCallOp (opsF0 f)[pc + 1]? = false := by
  decide

theorem label_facts_of (P : ProgF0 mabi prog ret) {f pc : Nat} {l : Std.U32}
    (hl : prog.opAt f pc = some (.Label l)) :
    f < 3 ∧ addrF0 f (pc + 1) = addrF0 f pc ∧ depF0 f (pc + 1) = depF0 f pc ∧
    (startF0 f pc = true → startF0 f (pc + 1) = true) ∧ isCallOp (opsF0 f)[pc + 1]? = false := by
  have f3 := func_lt_opAt P hl
  rw [opAt_f0 P.funcs f3] at hl
  have lt := (List.getElem?_eq_some_iff.mp hl).1
  exact ⟨f3, label_facts f f3 pc lt (by rw [hl]; rfl)⟩

/-- **The running blocks of F0** (`runningPlan_of`): labels merge into the next op's block, the
other ops by `other_f0`; the yield sites by `yield1_f0` / `cold2_f0`; the apply call group by
`ApplyPlanX86` (OPEN). -/
theorem runningPlanF0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (T : TblF0 (W := W) tbl thunkOf unpack exportOf)
    (yrel : RelocAtX86 relocs 350 "beamrt_yield_thunk")
    (thunk : ThunkReturnX86 codeF0 relocs abi runtime (x86RedsBackend codeF0) costsF0
      (yieldClass mabi prog runtime tbl))
    (kill : YieldKillEnd abi runtime mabi prog tbl)
    (apply : ApplyPlanX86 codeF0 relocs abi runtime (x86RedsBackend codeF0) costsF0 mabi prog tbl ret
      depF0 startF0) :
    RunningPlan codeF0 relocs abi runtime (x86RedsBackend codeF0) costsF0 mabi prog tbl ret depF0
      startF0 (invF0 prog) := by
  have S : SitesF0 codeF0 relocs abi runtime mabi prog tbl ret := {
    yield1 := yield1_f0 quiet plain P T.table yrel thunk kill
    cold2 := cold2_f0 quiet plain P T.table yrel thunk kill
    apply := by
      intro t ms f k hfk h guard
      have f3 : f < 3 := by omega
      have h0 := h.op P f3 0
      have h1 := h.op P f3 1
      simp only [Nat.add_zero] at h0
      have hop1 : (opsF0 f)[k + 1]? = some (.CallFunc (0xfffffffc#u32) (1#u32)) := by
        rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      obtain ⟨d, v, hop0⟩ : ∃ d v, (opsF0 f)[k]? = some (.MovRI d v) := by
        rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, _, rfl⟩
      have hk := T.apply f3 hop1
      exact apply t ms d v _ _ .applyMfaPacked h.running h.pending h.frames h.rel h.top h.facts
        (by rw [h.hf, h.hk]; rcases hfk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
        guard (h0.trans hop0) (h1.trans hop1)
        (by rw [T.table]; exact hk) }
  have la : ∀ f pc l, prog.opAt f pc = some (.Label l) →
      opAddrOf prog f (pc + 1) = opAddrOf prog f pc := by
    intro f pc l hl
    obtain ⟨f3, ha, -⟩ := label_facts_of P hl
    have lab : LabelAt (opsF0 f) l pc := by unfold LabelAt; rw [← opAt_f0 P.funcs f3]; exact hl
    obtain ⟨h1, h2⟩ := label_first f3 lab
    rw [P.addr_eq f3 h1, P.addr_eq f3 h2]; exact ha
  have ld : ∀ f pc l, prog.opAt f pc = some (.Label l) → depF0 f (pc + 1) = depF0 f pc :=
    fun f pc l hl => (label_facts_of P hl).2.2.1
  have lc : ∀ f pc l, prog.opAt f pc = some (.Label l) → tbl.calleeAt prog f (pc + 1) = none := by
    intro f pc l hl
    obtain ⟨f3, -, -, -, nc⟩ := label_facts_of P hl
    unfold AbiTable.calleeAt
    rw [opAt_f0 P.funcs f3]
    revert nc
    cases (opsF0 f)[pc + 1]? with
    | none => intro; rfl
    | some op => cases op <;> simp [isCallOp]
  have ls : ∀ f pc l, prog.opAt f pc = some (.Label l) → startF0 f pc = true →
      startF0 f (pc + 1) = true :=
    fun f pc l hl => (label_facts_of P hl).2.2.2.1
  intro t ms
  exact runningPlan_of (invF0_closed P T) la ld lc ls
    (fun running pending frames rel top facts starts inv guard nonLabel =>
      other_f0 quiet plain P S running pending frames rel top facts starts inv guard nonLabel)

/-- **The first hop on the F0 sample, x86-64 (B4)**: the ranked simulation of the ISA run of the
certified F0 image by `MachEv` over the F0 program. Premises: the code is quiet (`CodeQuietX86`),
the relocation facts (`BodyPlain`, the yield thunk's relocation), the F0 program data
(`ProgF0`) and table (`TblF0`), the yield thunk's contract and kill end, the return landing,
and `ApplyPlanX86` (OPEN). -/
noncomputable def firstHopF0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (T : TblF0 (W := W) tbl thunkOf unpack exportOf)
    (yrel : RelocAtX86 relocs 350 "beamrt_yield_thunk")
    (thunk : ThunkReturnX86 codeF0 relocs abi runtime (x86RedsBackend codeF0) costsF0
      (yieldClass mabi prog runtime tbl))
    (kill : YieldKillEnd abi runtime mabi prog tbl)
    (apply : ApplyPlanX86 codeF0 relocs abi runtime (x86RedsBackend codeF0) costsF0 mabi prog tbl ret
      depF0 startF0)
    (land : ReturnLandingX86 codeF0 abi mabi prog ret)
    (landOk : ∀ {ms : State W}, Guard Arch.x86 mabi prog tbl ms →
      OffInMemX86 prog ms ∧ LandingValX86 mabi prog ms) (noSite : costsF0 ret = none) :
    RankedSimulationRel (X86Edge codeF0 relocs abi runtime (x86RedsBackend codeF0) costsF0)
      (EventFinal abi) (MachEvStep Arch.x86 mabi prog tbl runtime)
      (BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl)) (Guard Arch.x86 mabi prog tbl) :=
  x86FirstHop (invF0 prog) (fun ha e => invF0_closed P T ha e)
    (runningPlanF0 quiet plain P T yrel thunk kill apply) quiet land landOk pcOfF0 noSite (trapNoSiteF0 plain)

/-- **The first hop's local progress on F0**: a native state related to a guarded `MachEv` state
steps, ends or is at `failStopAt`, unless the `MachEv` state silently reaches a `fault`
(`BlockCover.live`: a lane state steps; an exit is live, by its quiet or reduction step,
`ReturnLandingX86.done` at the landing, or `ThunkReturnX86`'s RT-THUNK-TERMINATES clause at a thunk
entry; at a `ud2` the middle state is, or silently reaches, the `fault` after `Trap`). -/
theorem firstHopF0_live (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (T : TblF0 (W := W) tbl thunkOf unpack exportOf)
    (yrel : RelocAtX86 relocs 350 "beamrt_yield_thunk")
    (thunk : ThunkReturnX86 codeF0 relocs abi runtime (x86RedsBackend codeF0) costsF0
      (yieldClass mabi prog runtime tbl))
    (kill : YieldKillEnd abi runtime mabi prog tbl)
    (apply : ApplyPlanX86 codeF0 relocs abi runtime (x86RedsBackend codeF0) costsF0 mabi prog tbl ret
      depF0 startF0)
    (land : ReturnLandingX86 codeF0 abi mabi prog ret)
    (landOk : ∀ {ms : State W}, Guard Arch.x86 mabi prog tbl ms →
      OffInMemX86 prog ms ∧ LandingValX86 mabi prog ms) (noSite : costsF0 ret = none)
    {t : EventState X86St W} {ms : State W} {owed : Trace}
    (related : (firstHopF0 quiet plain P T yrel thunk kill apply land landOk noSite).related t ms owed)
    (guarded : Guard Arch.x86 mabi prog tbl ms) :
    ((∃ out v, X86Edge codeF0 relocs abi runtime (x86RedsBackend codeF0) costsF0 t out v) ∨
      (∃ out final, EventFinal abi t out final) ∨ abi.failStopAt t.cpu) ∨
      ∃ k pre m', RelSeg (MachEvStep Arch.x86 mabi prog tbl runtime) ms k pre m' ∧
        m'.outcome = .fault :=
  (x86Cover (invF0 prog) (fun ha e => invF0_closed P T ha e)
    (runningPlanF0 quiet plain P T yrel thunk kill apply) quiet land landOk pcOfF0 noSite
    (trapNoSiteF0 plain)).live related guarded

/-! ## The boot state is related -/

theorem boot_tables : ∀ f, f < 3 → depF0 f 0 = false ∧ startF0 f 0 = true ∧ critF0 f 0 = false := by
  decide

/-- The block start at a `MachEv` initial state of an F0 function. -/
theorem boot_block {f : Nat} (f3 : f < 3) {t : EventState X86St W} {s0 : State W}
    (init : MachEv.Init Arch.x86 mabi prog f s0) (rel : IsaMachEvRelX86 mabi prog s0 t.cpu) :
    X86Block codeF0 mabi prog ret depF0 startF0 t s0 [] ∧ invF0 prog s0 := by
  obtain ⟨hf, hpc, hfr, hrun, -, hra, henv, -, hpend, -, -, hhi, hal, hlim1, hlim2, -⟩ := init
  obtain ⟨d0, s0', c0⟩ := boot_tables f f3
  simp only [Arch.x86] at hra hhi hal hlim1 hlim2
  have top : TopRet mabi depF0 prog s0 :=
    ⟨s0.m.regs 4, by simpa [raOf, Arch.x86] using hra, by omega, hhi, by rw [hf, hpc, d0]; rfl⟩
  have facts : TopFacts depF0 prog s0 := by
    unfold TopFacts
    refine ⟨by rw [hf]; exact henv, fun h => ?_, by omega⟩
    rw [hf, hpc, d0] at h; cases h
  have inv : invF0 prog s0 :=
    invF0_of_out (fun x hx => by rw [hfr] at hx; cases hx) (by rw [hf, hpc]; exact c0)
  exact ⟨⟨rfl, Or.inl ⟨hrun, hpend, hfr, rel, top, facts, by rw [hf, hpc]; exact s0'⟩⟩, inv⟩

/-- **A boot state is a block start of `firstHopF0`** (F0-BOOT): a `MachEv` initial state of an
F0 function (`MachEv.Init`) related to the native state by `IsaMachEvRelX86` is related to it by
the first hop, with nothing owed. -/
theorem firstHopF0_related_init (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (T : TblF0 (W := W) tbl thunkOf unpack exportOf)
    (yrel : RelocAtX86 relocs 350 "beamrt_yield_thunk")
    (thunk : ThunkReturnX86 codeF0 relocs abi runtime (x86RedsBackend codeF0) costsF0
      (yieldClass mabi prog runtime tbl))
    (kill : YieldKillEnd abi runtime mabi prog tbl)
    (apply : ApplyPlanX86 codeF0 relocs abi runtime (x86RedsBackend codeF0) costsF0 mabi prog tbl ret
      depF0 startF0)
    (land : ReturnLandingX86 codeF0 abi mabi prog ret)
    (landOk : ∀ {ms : State W}, Guard Arch.x86 mabi prog tbl ms →
      OffInMemX86 prog ms ∧ LandingValX86 mabi prog ms) (noSite : costsF0 ret = none)
    {f : Nat} (f3 : f < 3) {t : EventState X86St W} {s0 : State W}
    (init : MachEv.Init Arch.x86 mabi prog f s0) (rel : IsaMachEvRelX86 mabi prog s0 t.cpu) :
    (firstHopF0 quiet plain P T yrel thunk kill apply land landOk noSite).related t s0 [] :=
  BlockCover.related_of_block _ (boot_block f3 init rel)

/-- The x-entry of F0 function `f` (`encode_xentry`, the address `beamrt_call_xentry` jumps to):
`jmp` to op 0 for `f/0` (310) and `module_info/0` (315); `mov rdi, [r15 + 0x68]` (the argument
from `ctx.x_regs[0]`) then `jmp` for `module_info/1` (320). -/
def xentryAddrF0 (f : Nat) : Nat := if f = 0 then 310 else if f = 1 then 315 else 320

/-- The native state after the x-entry of `f`: at op 0, with the argument loaded for
`module_info/1`; flags and the rest unchanged. -/
def xentryPostF0 (f : Nat) (x : X86St) : X86St :=
  if f = 2 then { ((x.write 7 (x.mem.read64 (x.addr 15 104#32))).adv 4) with pc := addrF0 2 0 }
  else { x with pc := addrF0 f 0 }

theorem zoneXentry (plain : BodyPlain codeF0 relocs) {lo hi : Nat}
    (hr : 310 ≤ lo ∧ hi ≤ 329) (sites : noSiteIn lo hi = true) :
    X86PlainZone codeF0 relocs costsF0 lo hi := by
  refine ⟨by have := plain.len; omega, fun p hlo hp => ?_⟩
  obtain ⟨a, b⟩ := plain.2 p (Or.inr (Or.inr (Or.inr (by omega))))
  exact ⟨noSiteIn_spec sites p hlo hp, a, b⟩

theorem jmpStep_f0 (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    {x : X86St} {d : BitVec 32} {a : Nat}
    (hr : 310 ≤ x.pc ∧ x.pc + 1 ≤ 329) (sites : noSiteIn x.pc (x.pc + 1) = true)
    (hb : X86BytesAt codeF0 x.pc (jmp32Bytes d)) (ht : x86Target x.pc 5 d = some a) :
    (x86LTSR codeF0 relocs).step x none { x with pc := a } ∧
      QuietPoint (x86LTSR codeF0 relocs) abi (x86RedsBackend codeF0) costsF0 x := by
  have zone := zoneXentry plain hr sites
  obtain ⟨-, notExtern, noReloc⟩ := zone.2 x.pc (Nat.le_refl _) (Nat.lt_succ_self _)
  refine ⟨?_, quietPoint_of quiet pcOfF0 zone (Nat.le_refl _) (Nat.lt_succ_self _) hb
    (decode_jmp32 d) ?_⟩
  · refine x86LTSR_step_of notExtern noReloc (x86_step hb (decode_jmp32 d) ?_)
    rw [jmp32Bytes_length]
    simp only [le32, List.map_cons, List.map_nil]
    apply ExecX86.jmp
    convert ht using 2
    exact le32val_le32 d
  · rintro ⟨d', r', heq, -⟩
    simp only [Inst.mk.injEq] at heq
    exact absurd heq.1 (by decide)

/-- `mov rdi, [r15 + 0x68]` -/
def movRdiCtx0Bytes : List Std.U8 := [73#u8, 139#u8, 127#u8, 104#u8]

/-- **A booted native state is related to the `MachEv` boot state** (F0-BOOT, B3's
`BootNative`): at the x-entry of `f`, with the state after the x-entry (`xentryPostF0`) related
to a `MachEv` initial state `s0` by `IsaMachEvRelX86`, the booted state is on the lane of the
block of `s0` (the x-entry's instructions are a quiet prefix of it), with nothing owed. -/
theorem firstHopF0_related_boot (quiet : CodeQuietX86 codeF0 abi) (plain : BodyPlain codeF0 relocs)
    (P : ProgF0 mabi prog ret) {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (T : TblF0 (W := W) tbl thunkOf unpack exportOf)
    (yrel : RelocAtX86 relocs 350 "beamrt_yield_thunk")
    (thunk : ThunkReturnX86 codeF0 relocs abi runtime (x86RedsBackend codeF0) costsF0
      (yieldClass mabi prog runtime tbl))
    (kill : YieldKillEnd abi runtime mabi prog tbl)
    (apply : ApplyPlanX86 codeF0 relocs abi runtime (x86RedsBackend codeF0) costsF0 mabi prog tbl ret
      depF0 startF0)
    (land : ReturnLandingX86 codeF0 abi mabi prog ret)
    (landOk : ∀ {ms : State W}, Guard Arch.x86 mabi prog tbl ms →
      OffInMemX86 prog ms ∧ LandingValX86 mabi prog ms) (noSite : costsF0 ret = none)
    {f : Nat} (f3 : f < 3) {native : EventState X86St W} {s0 : State W}
    (init : MachEv.Init Arch.x86 mabi prog f s0) (entry : native.cpu.pc = xentryAddrF0 f)
    (rel : IsaMachEvRelX86 mabi prog s0 (xentryPostF0 f native.cpu)) :
    (firstHopF0 quiet plain P T yrel thunk kill apply land landOk noSite).related native s0 [] := by
  obtain ⟨x, w⟩ := native
  simp only at entry rel
  let t0 : EventState X86St W := ⟨xentryPostF0 f x, w⟩
  have blk := boot_block (codeF0 := codeF0) (ret := ret) (t := t0) f3 init rel
  refine ⟨t0, blk, fun g => ?_⟩
  obtain ⟨n, u, lane, exit⟩ := (x86Cover (invF0 prog) (fun ha e => invF0_closed P T ha e)
    (runningPlanF0 quiet plain P T yrel thunk kill apply) quiet land landOk pcOfF0 noSite
    (trapNoSiteF0 plain)).plan blk g
  have : f = 0 ∨ f = 1 ∨ f = 2 := by omega
  rcases this with rfl | rfl | rfl
  · obtain ⟨st, qp⟩ := jmpStep_f0 quiet plain (x := x) (d := 0xfffffec5#32) (a := addrF0 0 0) (by rw [entry]; decide)
      (by rw [entry]; decide) (by rw [entry]; exact plain.bytes (bytesAt_of (by decide)))
      (by rw [entry]; decide)
    exact ⟨n + 1, u, Lane.quietCons qp st lane, exit⟩
  · obtain ⟨st, qp⟩ := jmpStep_f0 quiet plain (x := x) (d := 0xfffffec8#32) (a := addrF0 1 0) (by rw [entry]; decide)
      (by rw [entry]; decide) (by rw [entry]; exact plain.bytes (bytesAt_of (by decide)))
      (by rw [entry]; decide)
    exact ⟨n + 1, u, Lane.quietCons qp st lane, exit⟩
  · -- `mov rdi, [r15 + 0x68]`
    have zone := zoneXentry plain (lo := 320) (hi := 324) ⟨by decide, by decide⟩ (by decide)
    have hb : X86BytesAt codeF0 x.pc movRdiCtx0Bytes := by
      rw [entry]; exact plain.bytes (bytesAt_of (by decide))
    have dl : decodeX86 (movRdiCtx0Bytes.map (·.bv)) =
        some ⟨0, true, [0x8B], 7, some (.mem 15 104#32), []⟩ := by decide
    obtain ⟨-, notExtern, noReloc⟩ := zone.2 x.pc (by rw [entry]; decide) (by rw [entry]; decide)
    have st₀ : (x86LTSR codeF0 relocs).step x none
        ((x.write 7 (x.mem.read64 (x.addr 15 104#32))).adv movRdiCtx0Bytes.length) :=
      x86LTSR_step_of notExtern noReloc (x86_step hb dl ExecX86.load64)
    have qp₀ : QuietPoint (x86LTSR codeF0 relocs) abi (x86RedsBackend codeF0) costsF0 x :=
      quietPoint_of quiet pcOfF0 zone (by rw [entry]; decide) (by rw [entry]; decide) hb dl (by
        rintro ⟨d', r', heq, -⟩
        simp only [Inst.mk.injEq] at heq
        exact absurd heq.1 (by decide))
    let x₁ := (x.write 7 (x.mem.read64 (x.addr 15 104#32))).adv 4
    have pc₁ : x₁.pc = 324 := by
      show x.pc + 4 = 324; rw [entry]; rfl
    obtain ⟨st₁, qp₁⟩ := jmpStep_f0 quiet plain (x := x₁) (d := 0xfffffef0#32) (a := addrF0 2 0)
      (by rw [pc₁]; decide) (by rw [pc₁]; decide)
      (by rw [pc₁]; exact plain.bytes (bytesAt_of (by decide))) (by rw [pc₁]; decide)
    exact ⟨n + 2, u, Lane.quietCons qp₀ st₀ (Lane.quietCons qp₁ st₁ lane), exit⟩

end

end BeamcProofs.Top.F0.FirstHopX86

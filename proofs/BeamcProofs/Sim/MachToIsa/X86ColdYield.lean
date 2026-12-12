/-
**The cold yield site on x86-64 (B4)**: a yield site whose frame copies the encoder moved into a
cold stub (`encode/native/cold_copies.rs`: `emit_copies` collects the run of frame copies before the
call into a stub reached by `call`, and the shared `Tail::Yield` ends it).

* The site is `call stub`; the stub is the frame copies, each `Store rᵢ → [rsp + offᵢ]` encoded
  as `mov [rsp + offᵢ + 8], rᵢ` (the `call` pushed the return address), then Front B's yield tail
  `mov rdi, r15; jmp beamrt_yield_thunk` (`X86CopiesAt`, `StoresAt`).
* `coldYield_plan`: the `call`, the copies, the `mov` and the `jmp` are the lane; the Mach side is
  one `localOp` `Store` edge per copy, then `yield_tail` (`MovRR` + `rtCall`). The thunk sees the
  memory of the stores with the return address pushed: the writes are to disjoint words
  (`write64_comm`), so the order does not matter. `yield_plan` is the case of no copies with the
  call landing on the tail directly (`module_info/0`); F0's `module_info/1` site is one copy.
* That the stub bytes are the encoder's for these ops is the encode validator's (V1b:
  `encode/verify.rs`, rules "x86 frame-copy stub" / "x86 shared Yield/GcAlloc tail"); here they
  are premises (`X86CopiesAt`, the tail bytes).
-/
import BeamcProofs.Sim.MachToIsa.X86Thunk

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv
open BeamcProofs.Top (Lane BlockExit RelSeg)

/-! ## Disjoint words commute -/

theorem write64_update_comm (m : Memory) (p v x : BitVec 64) (c : BitVec 8)
    (hx : ∀ i < 8, x ≠ p + BitVec.ofNat 64 i) :
    Memory.write64 (Function.update m x c) p v = Function.update (m.write64 p v) x c := by
  unfold Memory.write64
  have hx' : ∀ i ∈ List.range 8, x ≠ p + BitVec.ofNat 64 i :=
    fun i hi => hx i (List.mem_range.mp hi)
  clear hx
  generalize List.range 8 = l at *
  induction l generalizing m with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [Function.update_comm (hx' i (List.mem_cons_self ..)),
      ih _ (fun j hj => hx' j (List.mem_cons_of_mem _ hj))]

/-- Writes of two words that do not overlap commute. -/
theorem write64_comm (m : Memory) (a b v w : BitVec 64) (h : Far a b) :
    (m.write64 a v).write64 b w = (m.write64 b w).write64 a v := by
  have key : ∀ l : List Nat, (∀ i ∈ l, i < 8) → ∀ m : Memory,
      Memory.write64 (l.foldl (fun bytes i => Function.update bytes (a + BitVec.ofNat 64 i)
        (v.extractLsb' (8 * i) 8)) m) b w =
      l.foldl (fun bytes i => Function.update bytes (a + BitVec.ofNat 64 i)
        (v.extractLsb' (8 * i) 8)) (m.write64 b w) := by
    intro l
    induction l with
    | nil => intro _ m; rfl
    | cons i rest ih =>
      intro hl m
      simp only [List.foldl_cons]
      rw [ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)), write64_update_comm]
      intro j hj
      exact far_byte a b h i j (hl i (List.mem_cons_self ..)) hj
  exact key (List.range 8) (fun i hi => List.mem_range.mp hi) m

theorem Far.symm {a b : BitVec 64} (h : Far a b) : Far b a := by
  unfold Far at *
  bv_omega

/-! ## The copies -/

/-- The Mach state after the frame copies `cs` (`Store r → [rsp + off]` each). -/
def storesM (m : MState) : List (Std.U8 × Std.I32) → MState
  | [] => m
  | (r, off) :: cs => storesM ((m.store64 r.val 4 off).adv) cs

theorem storesM_regs (m : MState) (cs : List (Std.U8 × Std.I32)) :
    (storesM m cs).regs = m.regs := by
  induction cs generalizing m with
  | nil => rfl
  | cons c cs ih => obtain ⟨r, off⟩ := c; exact ih _

theorem storesM_flags (m : MState) (cs : List (Std.U8 × Std.I32)) :
    (storesM m cs).flags = m.flags ∧ (storesM m cs).mulOverflow = m.mulOverflow ∧
      (storesM m cs).xflags = m.xflags ∧ (storesM m cs).env = m.env := by
  induction cs generalizing m with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons c cs ih => obtain ⟨r, off⟩ := c; exact ih _

theorem storesM_pc (m : MState) (cs : List (Std.U8 × Std.I32)) :
    (storesM m cs).pc = m.pc + cs.length := by
  induction cs generalizing m with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨r, off⟩ := c
    show (storesM _ cs).pc = _
    rw [ih]; simp only [MState.adv, MState.store64, List.length_cons]; omega

/-- A word apart from every copy's slot reads the same after the copies. -/
theorem storesM_read_far (m : MState) (cs : List (Std.U8 × Std.I32)) (a : BitVec 64)
    (h : ∀ c ∈ cs, Far a (m.regs 4 + c.2.bv.signExtend 64)) :
    (storesM m cs).mem.read64 a = m.mem.read64 a := by
  induction cs generalizing m with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨r, off⟩ := c
    show (storesM _ cs).mem.read64 a = _
    have hr : ((m.store64 r.val 4 off).adv).regs = m.regs := rfl
    have ih' := ih ((m.store64 r.val 4 off).adv) (by
      rw [hr]; exact fun c hc => h c (List.mem_cons_of_mem _ hc))
    rw [ih']
    show (m.mem.write64 (m.addr 4 off) (m.regs r.val)).read64 a = _
    have hf : Far a (m.regs 4 + off.bv.signExtend 64) := h (r, off) (List.mem_cons_self ..)
    have ha : m.addr 4 off = m.regs 4 + off.bv.signExtend 64 := rfl
    rw [ha]
    exact read64_write64_far m.mem a _ (m.regs r.val) hf

/-- The ops `Store rᵢ → [rsp + offᵢ]` from op `p` on. -/
def StoresAt (ops : List mach.MachOp) : Nat → List (Std.U8 × Std.I32) → Prop
  | _, [] => True
  | p, (r, off) :: cs => ops[p]? = some (.Store r 4#u8 off) ∧ StoresAt ops (p + 1) cs

/-- The stub bytes of the copies `cs` from `p` to `q`: each `mov [rsp + d], r` with
`d = off + 8` (below the return address the `call` pushed), at a plain pc. -/
def X86CopiesAt (code : List Std.U8) (relocs : List Reloc) (costs : Nat → Option Nat) :
    Nat → List (Std.U8 × Std.I32) → Nat → Prop
  | p, [], q => q = p
  | p, (r, off) :: cs, q => ∃ (bs : List Std.U8) (d : BitVec 32), X86BytesAt code p bs ∧
      decodeX86 (bs.map (·.bv)) = some ⟨0, true, [0x89], r.bv.setWidth 4, some (.mem 4 d), []⟩ ∧
      d.signExtend 64 = off.bv.signExtend 64 + 8 ∧ X86PlainZone code relocs costs p (p + 1) ∧
      X86CopiesAt code relocs costs (p + bs.length) cs q

theorem QuietN.append {W : Type} {I : LTS} {abi : EventABI I.St W} {reds : RedsBackend I.St}
    {costs : Nat → Option Nat} {n k : Nat} {s t u : I.St} (p : QuietN I abi reds costs n s t)
    (q : QuietN I abi reds costs k t u) : QuietN I abi reds costs (n + k) s u := by
  induction p with
  | zero => simpa using q
  | @succ n' _ _ _ here step _ ih =>
    rw [show n' + 1 + k = (n' + k) + 1 by omega]
    exact .succ here step (ih q)

theorem RegsRelX86.of_mem {m m' : MState} {s : X86St} (h : RegsRelX86 m s)
    (regs : m'.regs = m.regs) (flags : m'.flags = m.flags) (ov : m'.mulOverflow = m.mulOverflow)
    (xf : m'.xflags = m.xflags) : RegsRelX86 m' { s with mem := m'.mem } :=
  ⟨fun r hr => by rw [regs]; exact h.tracked r hr,
   fun a b hab => RegsRelX86Core.cmp h a b (by rw [← flags]; exact hab), rfl,
   fun o ho => RegsRelX86Core.overflow h o (by rw [← ov]; exact ho),
   fun src hs => RegsRelX86Core.xflags h src (by rw [← xf]; exact hs)⟩

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
  {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}
  {start : Nat → Nat → Bool}

/-- **The copies run**: from a stub state `y` at the copies (SP the Mach SP less the pushed return
address, the other registers the Mach ones, the memory the Mach memory with `ra` pushed), the
copies are quiet native steps to the end of the copies, one `Store` edge each; after them the
memory is the Mach memory after the stores, with `ra` pushed. -/
theorem copies_run (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {ops : List mach.MachOp} {ra : BitVec 64} {F : Nat} (hF : F < 2 ^ 31) :
    ∀ (cs : List (Std.U8 × Std.I32)) (p q : Nat) (ms : State W) (y : X86St),
      ms.outcome = .running → prog.funcs[ms.func]? = some ops → StoresAt ops ms.m.pc cs →
      X86CopiesAt code relocs costs p cs q → y.pc = p →
      (∀ c ∈ cs, c.1.val < 16 ∧ c.1.val ≠ 4 ∧ (c.2.bv.signExtend 64).toNat + 8 ≤ F) →
      y.r 4 = ms.m.regs 4 - 8 → (∀ r, r < 16 → r ≠ 4 → y.r r = ms.m.regs r) →
      y.mem = ms.m.mem.write64 (ms.m.regs 4 - 8) ra →
      (∀ c ∈ cs, Far (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit))
        (ms.m.regs 4 + c.2.bv.signExtend 64)) →
      ∃ k y', QuietN (x86LTSR code relocs) abi reds costs k y y' ∧ y'.pc = q ∧ y'.r = y.r ∧
        y'.mem = (storesM ms.m cs).mem.write64 (ms.m.regs 4 - 8) ra ∧
        RelSeg (MachEvStep Arch.x86 mabi prog tbl runtime) ms cs.length []
          { ms with m := storesM ms.m cs } := by
  intro cs
  induction cs with
  | nil =>
    intro p q ms y _ _ _ hq hy _ _ _ hmem _
    exact ⟨0, y, .zero _, by rw [hy]; exact hq.symm, rfl, hmem, .nil _⟩
  | cons c cs ih =>
    obtain ⟨r, off⟩ := c
    intro p q ms y running hfn hstores hcopies hy hslots h4 hr hmem hlim
    obtain ⟨hop, hstores'⟩ := hstores
    obtain ⟨bs, d, hb, hd, hdisp, zone, hcopies'⟩ := hcopies
    obtain ⟨hr16, hr4, hoff⟩ := hslots _ (List.mem_cons_self ..)
    simp only at hr16 hr4 hoff
    -- the native copy
    have hb' : X86BytesAt code y.pc bs := by rw [hy]; exact hb
    let y₁ : X86St := ({ y with mem := y.mem.write64 (y.addr 4 d) (y.r (r.bv.setWidth 4).toNat) }).adv
      bs.length
    obtain ⟨-, notExtern, noReloc⟩ := zone.2 p (Nat.le_refl _) (Nat.lt_succ_self _)
    have step : (x86LTSR code relocs).step y none y₁ :=
      x86LTSR_step_of (by rw [hy]; exact notExtern) (by rw [hy]; exact noReloc)
        (x86_step hb' hd ExecX86.store64)
    have qp := quietPoint_of (relocs := relocs) (reds := reds) quiet pcOf zone
      (by rw [hy]) (by rw [hy]; exact Nat.lt_succ_self _) hb' hd (by
        rintro ⟨d', r', heq, -⟩
        simp only [Inst.mk.injEq] at heq
        exact absurd heq.1 (by decide))
    -- the Mach copy
    let ms₁ : State W := { ms with m := (ms.m.store64 r.val 4 off).adv }
    have hgb : IsGpr (4#u8) := by unfold IsGpr; decide
    have hgr : IsGpr r := by unfold IsGpr; omega
    have edge := MachEvStep.localOp (arch := Arch.x86) (abi := mabi) (tbl := tbl)
      (runtime := runtime) running hfn (MachStep.store hop hgr hgb) (by
        have h := hlim (r, off) (List.mem_cons_self ..)
        have four : (4#u8 : Std.U8).val = 4 := rfl
        unfold HeapLimitKept
        simp only [MState.adv, MState.store64, MState.addr, four]
        exact read64_write64_far _ _ _ _ h)
    have four : (4#u8 : Std.U8).val = 4 := rfl
    rw [four] at edge
    have slot : y.addr 4 d = ms.m.addr 4 off := by
      simp only [X86St.addr, MState.addr]
      rw [show ((4 : BitVec 4)).toNat = 4 from rfl, h4, hdisp]
      abel
    have val : y.r (r.bv.setWidth 4).toNat = ms.m.regs r.val := by
      rw [x86_reg4 r hr16]; exact hr _ hr16 hr4
    have far : Far (ms.m.regs 4 - 8) (ms.m.addr 4 off) := by
      simp only [MState.addr]
      unfold Far
      have : (off.bv.signExtend 64).toNat < 2 ^ 31 := by omega
      bv_omega
    have mem₁ : y₁.mem = ms₁.m.mem.write64 (ms₁.m.regs 4 - 8) ra := by
      show (y.mem.write64 (y.addr 4 d) (y.r (r.bv.setWidth 4).toNat)) = _
      rw [hmem, slot, val, write64_comm _ _ _ _ _ far]
      rfl
    obtain ⟨k, y', run, hq, hyr, hymem, path⟩ := ih (p + bs.length) q ms₁ y₁ running hfn hstores'
      hcopies' (by show y.pc + bs.length = _; rw [hy])
      (fun c hc => hslots c (List.mem_cons_of_mem _ hc)) h4 hr mem₁
      (fun c hc => hlim c (List.mem_cons_of_mem _ hc))
    refine ⟨k + 1, y', .succ qp step run, hq, hyr.trans rfl, hymem, ?_⟩
    exact RelSeg.cons edge path


/-- **The cold yield site** (`Store`s `cs`, then `MovRR rdi, r15` + `CallRt Yield`; the stores are
frame copies the encoder put in the stub): `call stub`, the copies (`copies_run`), `mov rdi, r15`
and `jmp` to the thunk are the lane; the Mach side is the `Store` edges, then `yield_tail` at
`msn` (the state after the stores). The copies write inside the frame (the frame is up, each slot
`[rsp + off, rsp + off + 8)` below the boot SP), apart from the boot return slot (`TopRet`) and
from every real `ctx` word (`Separated`). -/
theorem coldYield_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : tbl = abiTable (W := W) Arch.x86 thunkOf unpack exportOf)
    {t : EventState X86St W} {ms msn : State W} {ops : List mach.MachOp} {sym : Std.U32}
    {cs : List (Std.U8 × Std.I32)} {d d2 : BitVec 32} {stub q : Nat}
    (hmsn : msn = { ms with m := storesM ms.m cs })
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (frames : ms.frames = []) (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi dep prog ms)
    (hfn : prog.funcs[ms.func]? = some ops) (hstores : StoresAt ops ms.m.pc cs)
    (hi : ops[msn.m.pc]? = some (.MovRR 7#u8 15#u8))
    (hcall : ops[msn.m.pc + 1]? = some (.CallRt .Yield sym))
    (hslots : ∀ c ∈ cs, c.1.val < 16 ∧ c.1.val ≠ 4 ∧
      (c.2.bv.signExtend 64).toNat + 8 ≤ prog.frameSize ms.func)
    (hframe : prog.frameSize ms.func < 2 ^ 31) (room : prog.frameSize ms.func ≤ mabi.stackGuard)
    (up : cs = [] ∨ dep ms.func ms.m.pc = true)
    (depthIn : dep ms.func msn.m.pc = dep ms.func ms.m.pc)
    (hs : X86BytesAt code t.cpu.pc (call32Bytes d)) (ht : x86Target t.cpu.pc 5 d = some stub)
    (zone : X86PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 1))
    (copies : X86CopiesAt code relocs costs stub cs q)
    (htail : X86BytesAt code q (F0SiteWitness.movRdiR15Bytes ++ jmp32Bytes d2))
    (tzone : X86PlainZone code relocs costs q (q + 1)) (jmpCost : costs (q + 3) = none)
    (hrel : RelocAtX86 relocs (q + 3 + 1) "beamrt_yield_thunk") (hpc : t.cpu.pc + 5 < 2 ^ 64)
    (thunk : ThunkReturnX86 code relocs abi runtime reds costs (yieldClass mabi prog runtime tbl))
    (kill : YieldKillEnd abi runtime mabi prog tbl)
    (henv : ms.m.env = prog.consts ms.func) (hlo : ms.stackLo.toNat + 8 ≤ (ms.m.regs 4).toNat)
    (halign : (ms.m.regs 4).toNat % 8 = 0)
    (hentered : ms.entered = true ∨ prog.frameSize ms.func = 0)
    (hmap : (prog.stackRoots msn.func (msn.m.pc + 2)).isSome ∧
      ∀ fr ∈ msn.frames, (prog.stackRoots fr.func fr.retOp).isSome)
    (hroots : ∀ p : BitVec 64, MachEv.Loc.slot p ∈ machRoots Arch.x86 mabi prog
        { msn with m := (msn.m.set 7 (msn.m.regs 15)).adv } (msn.m.pc + 1 + 1) 0 →
      (msn.stackLo.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ msn.stackTop.toNat ∧ p.toNat % 8 = 0) ∨
      ∃ g, RootField g ∧ CtxReal mabi g ∧ p = ctxAt mabi msn g)
    (hdisj : ∀ f g, CtxReal mabi f → CtxReal mabi g → f ≠ g →
      (ctxAt mabi msn f).toNat + 8 ≤ (ctxAt mabi msn g).toNat ∨
        (ctxAt mabi msn g).toNat + 8 ≤ (ctxAt mabi msn f).toNat)
    (next : opAddrOf prog ms.func (msn.m.pc + 2) = t.cpu.pc + 5)
    (depth : dep ms.func (msn.m.pc + 2) = dep ms.func msn.m.pc)
    (startNext : start ms.func (msn.m.pc + 2) = true) (facts : TopFacts dep prog ms)
    (bootSafe : ∀ b : BitVec 64, msn.m.regs 4 =
      (if dep msn.func msn.m.pc then b - BitVec.ofNat 64 (prog.frameSize msn.func) else b) →
      ∀ a, InWord b a → ¬ InWord (msn.m.regs 4 - 8) a ∧
        ¬ RtWritable Arch.x86 mabi prog yieldRow
          { msn with m := (msn.m.set 7 (msn.m.regs 15)).adv } a) :
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  simp only at rel hs ht zone hpc next
  have regs := rel.match_.2
  have hreg : ∀ r, r < 16 → x.r r = ms.m.regs r := fun r h => regs.regs r h
  have regsN : (storesM ms.m cs).regs = ms.m.regs := storesM_regs _ _
  obtain ⟨flN, ovN, xfN, envN⟩ := storesM_flags ms.m cs
  -- `call stub`
  let x₁ : X86St := x.call 5 stub
  obtain ⟨-, notExtern₀, noReloc₀⟩ := zone.2 x.pc (Nat.le_refl _) (Nat.lt_succ_self _)
  have step₀ : (x86LTSR code relocs).step x none x₁ :=
    x86LTSR_step_of notExtern₀ noReloc₀ (x86_step hs (decode_call32 d)
      (by rw [call32Bytes_length]; exact x86_call32_exec x d stub ht))
  have qp₀ := quietPoint_of (relocs := relocs) (reds := reds) quiet pcOf zone (Nat.le_refl _)
    (Nat.lt_succ_self _) hs (decode_call32 d) (by
      rintro ⟨d', r', heq, -⟩
      simp only [Inst.mk.injEq] at heq
      exact absurd heq.1 (by decide))
  -- the copies
  have h4₁ : x₁.r 4 = ms.m.regs 4 - 8 := by
    simp [x₁, X86St.call, X86St.write, hreg 4 (by decide)]
  have hr₁ : ∀ r, r < 16 → r ≠ 4 → x₁.r r = ms.m.regs r := by
    intro r h16 h4
    simp [x₁, X86St.call, X86St.write, Function.update_of_ne h4, hreg r h16]
  have mem₁ : x₁.mem = ms.m.mem.write64 (ms.m.regs 4 - 8) (BitVec.ofNat 64 (x.pc + 5)) := by
    simp [x₁, X86St.call, X86St.write, hreg 4 (by decide), regs.mem]
  obtain ⟨b, hb', lo, hiB, hsp⟩ := top
  have slotIn : ∀ c ∈ cs, ms.stackLo.toNat ≤ (ms.m.regs 4 + c.2.bv.signExtend 64).toNat ∧
      (ms.m.regs 4 + c.2.bv.signExtend 64).toNat + 8 ≤ b.toNat ∧
      Far b (ms.m.regs 4 + c.2.bv.signExtend 64) := by
    intro c hc
    rcases up with rfl | hup
    · simp at hc
    obtain ⟨-, -, hoff⟩ := hslots c hc
    rw [hup] at hsp
    simp only [↓reduceIte] at hsp
    have hfs : prog.frameSize ms.func ≤ b.toNat := by omega
    have hf : (BitVec.ofNat 64 (prog.frameSize ms.func)).toNat = prog.frameSize ms.func := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, ?_, apart_frame hsp (by omega) (by have := ms.stackTop.isLt; omega) hoff⟩
    · rw [hsp]; bv_omega
    · rw [hsp]; bv_omega
  have hlim : ∀ c ∈ cs, Far (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit))
      (ms.m.regs 4 + c.2.bv.signExtend 64) := fun c hc => by
    obtain ⟨clo, -, -⟩ := slotIn c hc
    exact (apart_ctx (g := .heapLimit) rel.sep trivial clo (by have := (slotIn c hc).2.1; have := ms.stackTop.isLt; omega)).symm
  obtain ⟨k, y, crun, hyq, hyr, hymem, cpath⟩ :=
    copies_run (mabi := mabi) (prog := prog) (tbl := tbl) (runtime := runtime) quiet pcOf hframe cs
      stub q ms x₁ running hfn hstores copies rfl hslots h4₁ hr₁ mem₁ hlim
  -- the tail: `mov rdi, r15`, `jmp thunk`
  have hb₁ : X86BytesAt code y.pc F0SiteWitness.movRdiR15Bytes := by
    rw [hyq]; exact bytesAt_left htail
  let y₂ : X86St := (y.write 7 (y.r 15)).adv 3
  obtain ⟨-, notExtern₁, noReloc₁⟩ := tzone.2 q (Nat.le_refl _) (Nat.lt_succ_self _)
  have step₁ : (x86LTSR code relocs).step y none y₂ :=
    x86LTSR_step_of (by rw [hyq]; exact notExtern₁) (by rw [hyq]; exact noReloc₁)
      (x86_step hb₁ F0SiteWitness.decode_movRdiR15 (ExecX86.movRR (n := 3)))
  have qp₁ := quietPoint_of (relocs := relocs) (reds := reds) quiet pcOf tzone
    (by rw [hyq]) (by rw [hyq]; exact Nat.lt_succ_self _) hb₁ F0SiteWitness.decode_movRdiR15 (by
      rintro ⟨d', r', heq, -⟩
      simp only [Inst.mk.injEq] at heq
      exact absurd heq.1 (by decide))
  have pc₂ : y₂.pc = q + 3 := by show y.pc + 3 = _; rw [hyq]
  have hb₂ : X86BytesAt code y₂.pc (jmp32Bytes d2) := by
    have := bytesAt_right htail; rw [pc₂]; simpa [F0SiteWitness.movRdiR15Bytes] using this
  let x₃ : X86St := { y₂ with pc := externPc (y₂.pc + 1) }
  have step₂ : (x86LTSR code relocs).step y₂ none x₃ :=
    x86R_externJmp_step hb₂ (by rw [pc₂]; exact hrel)
  have in₂ : y₂.pc < code.length := by
    have h := hb₂; simp only [jmp32Bytes, List.singleton_append] at h; exact h.lt_length
  have qp₂ := quietPoint_pfx0 (relocs := relocs) (reds := reds) quiet pcOf in₂
    (by rw [pc₂]; exact jmpCost) hb₂ (decode_jmp32 d2) rfl
  have run : QuietN (x86LTSR code relocs) abi reds costs (1 + (k + 2)) x x₃ := by
    rw [show 1 + (k + 2) = (k + 2) + 1 by omega]
    exact .succ qp₀ step₀ (crun.append (.succ qp₁ step₁ (.succ qp₂ step₂ (.zero _))))
  -- the native state at the call, after the copies
  let s : X86St := { x with mem := (storesM ms.m cs).mem }
  have tr_ : x₃.r = Function.update (Function.update s.r 4 (s.r 4 - 8)) 7 (s.r 15) := by
    show Function.update y.r 7 (y.r 15) = _
    rw [hyr]
    funext j
    simp [x₁, s, X86St.write, X86St.call, Function.update]
  have tmem : x₃.mem = s.mem.write64 (s.r 4 - 8) (BitVec.ofNat 64 (s.pc + 5)) := by
    show y.mem = _
    rw [hymem, hreg 4 (by decide)]
  -- `msn`
  subst hmsn
  have regsS : RegsRelX86 (storesM ms.m cs) s :=
    regs.of_mem regsN flN ovN xfN
  -- the slots are apart from the boot return slot and from every real `ctx` word
  have topN : TopRet mabi dep prog { ms with m := storesM ms.m cs } := by
    refine ⟨b, ?_, lo, hiB, ?_⟩
    · show (storesM ms.m cs).mem.read64 b = _
      rw [storesM_read_far _ _ _ (fun c hc => (slotIn c hc).2.2)]; exact hb'
    · show (storesM ms.m cs).regs 4 = if dep ms.func (storesM ms.m cs).pc then _ else _
      rw [regsN, show (storesM ms.m cs).pc = ({ ms with m := storesM ms.m cs } : State W).m.pc
        from rfl, depthIn]; exact hsp
  have sepN : Separated Arch.x86 mabi { ms with m := storesM ms.m cs } := by
    have limit : (storesM ms.m cs).mem.read64
        (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) =
        ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) := by
      refine storesM_read_far _ _ _ (fun c hc => ?_)
      obtain ⟨clo, chi, -⟩ := slotIn c hc
      exact (apart_ctx (g := .heapLimit) rel.sep trivial clo (by omega)).symm
    have sep := rel.sep
    unfold Separated ctxWord at *
    simp only [regsN] at *
    rw [limit]; exact sep
  have kept : ∀ (r : Nat), (storesM ms.m cs).regs r = ms.m.regs r := fun r => by rw [regsN]
  have factsN : TopFacts dep prog { ms with m := storesM ms.m cs } :=
    facts.keep (storesM_flags ms.m cs).2.2.2 (by rw [storesM_regs]) depthIn
  have tail := yield_tail (code := code) (relocs := relocs) (abi := abi) (runtime := runtime)
    (reds := reds) (costs := costs) (ret := ret) (dep := dep) (start := start) htbl
    (ms := { ms with m := storesM ms.m cs }) (s := s) (x := x) (x₃ := x₃) (world := world)
    run running pending frames regsS sepN (by rw [kept]; exact rel.ctx)
    (by rw [kept]; exact rel.stackLo) (by rw [kept]; exact rel.stackTop) topN hfn hi hcall hrel
    (by show externPc (y₂.pc + 1) = _; rw [pc₂]) tr_ tmem hpc thunk kill (by show (storesM ms.m cs).env = _; rw [envN]; exact henv)
    (by rw [kept]; exact hlo) (by rw [kept]; exact halign) hentered hmap hroots hdisj next depth
    startNext factsN bootSafe
  obtain ⟨n, u, lane, exit⟩ := tail
  exact ⟨n, u, lane, BlockExit.prefix cpath rfl exit⟩

/-! ## The yield site's root and boot-slot premises

`yield_plan` / `coldYield_plan` take `hdisj`, `hroots` and `bootSafe` as premises; these lemmas
discharge them from the `ctx` layout (`AbiOk`'s `apart` / `small`), `Separated`, the boot return
slot bounds of `TopRet`, and the stack-map row of the site (every slot root in the frame). -/

theorem m64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl

/-- Distinct real `ctx` words do not overlap (with wrap-around: offsets are below `2 ^ 31`). -/
theorem ctxAt_disj {mabi : Abi} (ms : State W)
    (apart : ∀ f g, f ≠ g → CtxReal mabi f → CtxReal mabi g →
      mabi.ctxOff f + 8 ≤ mabi.ctxOff g ∨ mabi.ctxOff g + 8 ≤ mabi.ctxOff f)
    (small : ∀ f, CtxReal mabi f → mabi.ctxOff f + 8 ≤ 2 ^ 31) :
    ∀ f g, CtxReal mabi f → CtxReal mabi g → f ≠ g →
      (ctxAt mabi ms f).toNat + 8 ≤ (ctxAt mabi ms g).toNat ∨
        (ctxAt mabi ms g).toNat + 8 ≤ (ctxAt mabi ms f).toNat := by
  intro f g hf hg hne
  have h1 := apart f g hne hf hg
  have s1 := small f hf
  have s2 := small g hg
  have ha := ms.proc.ctxAddr.isLt
  simp only [ctxAt, BitVec.toNat_add, BitVec.toNat_ofNat, m64] at *
  rw [Nat.mod_eq_of_lt (a := mabi.ctxOff f) (by omega),
    Nat.mod_eq_of_lt (a := mabi.ctxOff g) (by omega)]
  omega

/-- The real `ctx` words lie outside the process stack (the stack clause of `Separated`). -/
def CtxOffStack (mabi : Abi) (ms : State W) : Prop :=
  ∀ f, CtxReal mabi f → (ctxAt mabi ms f).toNat + 8 ≤ ms.stackLo.toNat ∨
    ms.stackTop.toNat ≤ (ctxAt mabi ms f).toNat

theorem Separated.ctxOffStack {mabi : Abi} {ms : State W} (sep : Separated Arch.x86 mabi ms) :
    CtxOffStack mabi ms := fun f hf => (sep.2.2 f hf).2.2

/-- A `ctx` word is outside the process stack. -/
theorem ctx_not_stack {mabi : Abi} {ms : State W} (hs : CtxOffStack mabi ms)
    {f : CtxField} (hf : CtxReal mabi f) {a : BitVec 64} (hin : InWord (ctxAt mabi ms f) a)
    (lo : ms.stackLo.toNat ≤ a.toNat) (hi : a.toNat < ms.stackTop.toNat) : False := by
  have h := hs f hf
  simp only [InWord] at hin
  omega

/-- **The roots of a yield site** (frames empty, no live x registers): each slot root is an
aligned word of the process stack, else an exception `ctx` word. -/
theorem yield_hroots {mabi : Abi} {prog : Prog} (ms : State W) (k : Nat) (sp : BitVec 64)
    (hsp : ms.m.regs 4 = sp) (frames : ms.frames = [])
    (fit : ∀ o, FLoc.slot o ∈ (prog.stackRoots ms.func k).getD [] →
      ms.stackLo.toNat ≤ sp.toNat + o ∧ sp.toNat + o + 8 ≤ ms.stackTop.toNat ∧
        (sp.toNat + o) % 8 = 0) :
    ∀ p : BitVec 64, MachEv.Loc.slot p ∈ machRoots Arch.x86 mabi prog ms k 0 →
      (ms.stackLo.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ ms.stackTop.toNat ∧ p.toNat % 8 = 0) ∨
      ∃ g, RootField g ∧ CtxReal mabi g ∧ p = ctxAt mabi ms g := by
  intro p hp
  unfold machRoots at hp
  rw [frames] at hp
  simp only [List.flatMap_nil, List.append_nil, List.mem_append, Nat.zero_min, List.range_zero,
    List.map_nil, List.not_mem_nil, or_false] at hp
  rcases hp with h1 | h2
  · obtain ⟨fl, hfl, hat⟩ := List.mem_map.mp h1
    cases fl with
    | reg r => simp [FLoc.at] at hat
    | slot o =>
      simp only [FLoc.at, MachEv.Loc.slot.injEq, Arch.x86] at hat
      obtain ⟨l, h, al⟩ := fit o hfl
      have hlt := ms.stackTop.isLt
      have hsp' : (ms.m.regs 4 + BitVec.ofNat 64 o).toNat = sp.toNat + o := by
        rw [hsp, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega),
          Nat.mod_eq_of_lt (by omega)]
      left; rw [← hat, hsp']; exact ⟨l, h, al⟩
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      MachEv.Loc.slot.injEq] at h2
    rcases h2 with h2 | h2
    · right; exact ⟨.excReason, .inl rfl, trivial, h2⟩
    · right; exact ⟨.excTrace, .inr (.inl rfl), trivial, h2⟩

/-- **The boot return slot is safe across a yield**: the word at `bootSp` is neither the call's
return-address slot nor writable by the yield thunk (not a written `ctx` word, not a root, inside
the process stack). -/
theorem yield_bootSafe {mabi : Abi} {prog : Prog} {dep : Nat → Nat → Bool} (ms : State W)
    (bootSp : BitVec 64) (hs : CtxOffStack mabi ms) (frames : ms.frames = [])
    (lo : ms.stackLo.toNat + prog.frameSize ms.func ≤ bootSp.toNat)
    (hi : bootSp.toNat + 8 ≤ ms.stackTop.toNat)
    (hsp : ms.m.regs 4 =
      (if dep ms.func ms.m.pc then bootSp - BitVec.ofNat 64 (prog.frameSize ms.func) else bootSp))
    (hlo : ms.stackLo.toNat + 8 ≤ (ms.m.regs 4).toNat)
    (fit : ∀ o, FLoc.slot o ∈ (prog.stackRoots ms.func (ms.m.pc + 1 + 1)).getD [] →
      dep ms.func ms.m.pc = true ∧ o + 8 ≤ prog.frameSize ms.func) :
    ∀ b : BitVec 64, ms.m.regs 4 =
      (if dep ms.func ms.m.pc then b - BitVec.ofNat 64 (prog.frameSize ms.func) else b) →
      ∀ a, InWord b a → ¬ InWord (ms.m.regs 4 - 8) a ∧
        ¬ RtWritable Arch.x86 mabi prog yieldRow
          { ms with m := (ms.m.set 7 (ms.m.regs 15)).adv } a := by
  intro b hb a hab
  have hbb : b = bootSp := by
    rw [hsp] at hb
    split at hb
    · exact (BitVec.sub_left_inj _).mp hb |>.symm
    · exact hb.symm
  subst hbb
  have hlt := ms.stackTop.isLt
  have fsLt : prog.frameSize ms.func < 2 ^ 64 := by omega
  -- SP and the boot slot: `sp + frame = bootSp` (frame up) or `sp = bootSp`.
  have spb : (ms.m.regs 4).toNat + (if dep ms.func ms.m.pc then prog.frameSize ms.func else 0)
      = b.toNat := by
    rw [hsp]
    by_cases hd : dep ms.func ms.m.pc = true
    · have hle : BitVec.ofNat 64 (prog.frameSize ms.func) ≤ b := by
        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fsLt]; omega
      simp only [hd, if_true]
      rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fsLt]
      omega
    · simp only [hd, if_false, Bool.false_eq_true, Nat.add_zero]
  have spLe : (ms.m.regs 4).toNat ≤ b.toNat := by
    split at spb
    · omega
    · omega
  simp only [InWord] at hab
  have regs4 : ((ms.m.set 7 (ms.m.regs 15)).adv).regs 4 = ms.m.regs 4 := by
    simp [MState.adv, MState.set, Function.update]
  have pcK : ((ms.m.set 7 (ms.m.regs 15)).adv).pc + 1 = ms.m.pc + 1 + 1 := by
    simp [MState.adv, MState.set]
  have below : ¬ InWord (ms.m.regs 4 - 8) a := by
    simp only [InWord]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp; omega
  refine ⟨below, ?_⟩
  rintro (h | ⟨f, hf, -, hin⟩ | ⟨p, hp, hin⟩ | ⟨hout, -⟩)
  · have h2 := h.2
    change a.toNat < (((ms.m.set 7 (ms.m.regs 15)).adv).regs 4).toNat at h2
    rw [regs4] at h2; omega
  · exact ctx_not_stack hs hf hin (by omega) (by omega)
  · rw [pcK] at hp
    unfold machRoots at hp
    simp only [frames, List.flatMap_nil, List.append_nil, List.mem_append, yieldRow, osBodyRow,
      Nat.zero_min, List.range_zero, List.map_nil, List.not_mem_nil, or_false] at hp
    rcases hp with h1 | h2
    · obtain ⟨fl, hfl, hat⟩ := List.mem_map.mp h1
      cases fl with
      | reg r => simp [FLoc.at] at hat
      | slot o =>
        simp only [FLoc.at, MachEv.Loc.slot.injEq, Arch.x86, regs4] at hat
        obtain ⟨d, ho⟩ := fit o hfl
        simp only [d, ↓reduceIte] at spb
        subst hat
        simp only [InWord] at hin
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega),
          Nat.mod_eq_of_lt (by omega)] at hin
        omega
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        MachEv.Loc.slot.injEq] at h2
      rcases h2 with h2 | h2
      · exact ctx_not_stack hs (f := .excReason) trivial (by rw [h2] at hin; exact hin)
          (by omega) (by omega)
      · exact ctx_not_stack hs (f := .excTrace) trivial (by rw [h2] at hin; exact hin)
          (by omega) (by omega)
  · exact hout ⟨show ms.stackLo.toNat ≤ a.toNat by omega,
      show a.toNat < ms.stackTop.toNat by omega⟩

end BeamcProofs.Sim

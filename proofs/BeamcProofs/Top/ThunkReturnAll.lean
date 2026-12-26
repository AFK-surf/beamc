import BeamcProofs.Top.CutRtOps

/-!
# THUNK-RETURN with every runtime call of a small certified object returning (`CUT-WITNESS`, x86-64)

`ThunkReturnLive.liveAbi` returns from `apply_mfa_packed` and from the yield and stops the instance at every other
runtime entry. `retAbi` returns from three more, so the rows of `Raise`, `CallBifDirect` and `GrowStack` are met by a
return too:

* `beamrt_raise_thunk` (`raiseRet`): `THE_NON_VALUE` in `rax`; with a class in `rsi`, the class, the reason (`rdx`) and
  an empty trace go to the exception words; with class 0 the recorded exception stays;
* `beamrt_call_bif_direct` (`directRet`), when the key names `erlang:monotonic_time/1` and the argument in `rdx` is an
  immediate: the oracle's answer in `rax`, a small integer, or `THE_NON_VALUE` and `error:badarg` in the exception words;
* `beamrt_grow_stack_thunk` (`growRet`), when the reservation has room for the frame in `r10`: `ctx.stack_limit` goes
  down by the frame rounded up to 16. Without room the process ends there (`envEndAt .stackExhausted`), as beamrt's
  `stack_exhausted` does.

`ret_row` is the part the three rows share: a return that writes `rax` and some of the four `ctx` words `retFields`, and
nothing else, satisfies every clause of `RowSat` but the row's own effect. `ret_thunk` is the clause at every call site.

A return of `Raise` or `GrowStack` is a `gcAt` edge with no words, as the yield's is: `EventEdge` has no other edge for a
runtime step without an observable event, and `evGcSafepoint` is erased before traces are compared. No collection is
meant; neither row collects.
-/

namespace BeamcProofs.Top.ThunkReturnAll

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std Result
open beamc_core
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0 (Apart8 read64_write64_apart)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.VerifyLocalX86 (rt_u32_add rt_u32_sub thunk_first_func_id)
open BeamcProofs.Top
open BeamcProofs.Top.OpFactsX86Cert (symOfId thunkIdOf rtIdOf growId x86CalleeSym)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Top.LoadsImageWitness (landingReturn landingExit bootRetNat bootRetBV noLiterals bootRetBV_toNat
  returnLanding_ofF0)
open BeamcProofs.Top.CutRtOps (raiseSym bifSym nt_of_raiseSym nt_of_bifSym nt_of_growSym)
open BeamcProofs.Top.ThunkReturnLive

/-! ## The callees of the three symbols -/

/-- What names a non-empty symbol: a native thunk's id, a `CallRt`'s, or the grow thunk's. -/
theorem callee_cases {S : String} (ne : S ≠ "") {c : Callee} (h : x86CalleeSym c = S) :
    (∃ k, c = .thunk k ∧ abi_names.native_thunk.thunk_symbol (thunkIdOf k) = ok (some S)) ∨
    (∃ s nt g, c = .rt s ∧ abi_names.native_thunk.NativeThunk.from_rt s = ok nt ∧
      abi_names.native_thunk.NativeThunk.func_id nt = ok g ∧ abi_names.native_thunk.thunk_symbol g = ok (some S)) ∨
    (c = .grow ∧ ∃ g, abi_names.native_thunk.NativeThunk.func_id .GrowStack = ok g ∧
      abi_names.native_thunk.thunk_symbol g = ok (some S)) := by
  have zero : symOfId 0#u32 ≠ S := by
    intro h0
    have := thunk_symbol_of_symOfId h0 ne
    rw [thunk_symbol_zero] at this
    exact absurd (Result.ok_injective this) (by simp)
  cases c with
  | thunk k => exact .inl ⟨k, rfl, thunk_symbol_of_symOfId h ne⟩
  | rt s =>
    change symOfId (rtIdOf s) = S at h
    by_cases hex : ∃ nt g, abi_names.native_thunk.NativeThunk.from_rt s = ok nt ∧
        abi_names.native_thunk.NativeThunk.func_id nt = ok g
    · obtain ⟨nt, g, h1, h2⟩ := hex
      rw [rtIdOf_eq h1 h2] at h
      exact .inr (.inl ⟨s, nt, g, rfl, h1, h2, thunk_symbol_of_symOfId h ne⟩)
    · exfalso
      have e : rtIdOf s = 0#u32 := by
        unfold rtIdOf
        rw [dite_cond_eq_false (eq_false hex)]
      rw [e] at h
      exact zero h
  | grow =>
    change symOfId growId = S at h
    by_cases hex : ∃ g, abi_names.native_thunk.NativeThunk.func_id .GrowStack = ok g
    · have e : growId = hex.choose := by
        unfold growId
        rw [dite_cond_eq_true (eq_true hex)]
      rw [e] at h
      exact .inr (.inr ⟨rfl, _, hex.choose_spec, thunk_symbol_of_symOfId h ne⟩)
    · exfalso
      have e : growId = 0#u32 := by
        unfold growId
        rw [dite_cond_eq_false (eq_false hex)]
      rw [e] at h
      exact zero h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- No reserved thunk's symbol is `raiseSym`. -/
theorem thunk_not_raise (k : ThunkKind)
    (h : abi_names.native_thunk.thunk_symbol (thunkIdOf k) = ok (some raiseSym)) : False := by
  cases k <;>
  (unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol
     thunkIdOf at h
   rw [thunk_first_func_id] at h
   simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
     UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
     alloc.string.String.Insts.CoreConvertFromShared0Str.from, raiseSym, strText_toStr] at h)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- No reserved thunk's symbol is `growSym`. -/
theorem thunk_not_grow (k : ThunkKind)
    (h : abi_names.native_thunk.thunk_symbol (thunkIdOf k) = ok (some growSym)) : False := by
  cases k <;>
  (unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol
     thunkIdOf at h
   rw [thunk_first_func_id] at h
   simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
     UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
     alloc.string.String.Insts.CoreConvertFromShared0Str.from, growSym, strText_toStr] at h)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Only `CallBifDirect`'s reserved thunk is named `bifSym`. -/
theorem thunk_of_bif (k : ThunkKind)
    (h : abi_names.native_thunk.thunk_symbol (thunkIdOf k) = ok (some bifSym)) : k = .bifDirect := by
  cases k <;>
  first
  | rfl
  | (exfalso
     unfold abi_names.native_thunk.thunk_symbol abi_names.native_thunk.NativeThunk.func_symbol
       thunkIdOf at h
     rw [thunk_first_func_id] at h
     simp (config := { decide := true }) [rt_u32_add, rt_u32_sub, UScalar.add, UScalar.sub,
       UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, Result.ofOption,
       alloc.string.String.Insts.CoreConvertFromShared0Str.from, bifSym, strText_toStr] at h)

/-- **The callee of a relocation to `raiseSym` is `CallRt Raise`.** -/
theorem x86CalleeSym_raise_inj (c : Callee) (h : x86CalleeSym c = raiseSym) : c = .rt .Raise := by
  rcases callee_cases (by decide) h with ⟨k, rfl, hk⟩ | ⟨s, nt, g, rfl, h1, h2, h3⟩ | ⟨rfl, g, h1, h2⟩
  · exact (thunk_not_raise k hk).elim
  · obtain rfl := nt_of_raiseSym nt h2 h3
    cases s <;> first | rfl | (simp [abi_names.native_thunk.NativeThunk.from_rt] at h1)
  · cases nt_of_raiseSym _ h1 h2

/-- **The callee of a relocation to `bifSym` is `CallBifDirect`.** -/
theorem x86CalleeSym_bif_inj (c : Callee) (h : x86CalleeSym c = bifSym) : c = .thunk .bifDirect := by
  rcases callee_cases (by decide) h with ⟨k, rfl, hk⟩ | ⟨s, nt, g, rfl, h1, h2, h3⟩ | ⟨rfl, g, h1, h2⟩
  · rw [thunk_of_bif k hk]
  · obtain rfl := nt_of_bifSym nt h2 h3
    cases s <;> simp [abi_names.native_thunk.NativeThunk.from_rt] at h1
  · cases nt_of_bifSym _ h1 h2

/-- **The callee of a relocation to `growSym` is the grow thunk**, or a `CallRt GrowStack`, which has the same symbol; the
latter's row is not modelled (`unmodeledRow`), so no call site is inside its domain. -/
theorem x86CalleeSym_grow_inj (c : Callee) (h : x86CalleeSym c = growSym) : c = .grow ∨ c = .rt .GrowStack := by
  rcases callee_cases (by decide) h with ⟨k, rfl, hk⟩ | ⟨s, nt, g, rfl, h1, h2, h3⟩ | ⟨rfl, -⟩
  · exact (thunk_not_grow k hk).elim
  · obtain rfl := nt_of_growSym nt h2 h3
    cases s <;> first | exact .inr rfl | (simp [abi_names.native_thunk.NativeThunk.from_rt] at h1)
  · exact .inl rfl

/-! ## A return that writes `rax` and a few `ctx` words -/

/-- The `ctx` words the three returns write. -/
def retFields : List CtxField := [.stackLimit, .excClass, .excReason, .excTrace]

/-- Pop the return address, `rax := v`, write the `ctx` words `ws`. -/
def rtRet (s : X86St) (v : BitVec 64) (ws : List (CtxField × BitVec 64)) : X86St :=
  { pc := (s.mem.read64 (s.r 4)).toNat
    r := Function.update (Function.update s.r 4 (s.r 4 + 8)) 0 v
    flags := s.flags
    mem := ctxFold (s.r 15) s.mem ws }

variable {World : Type} {obj : Image} {xr : Nat} {R : Runtime World}

/-- The successor of the call at `ms1`: its next op, with the native registers and memory. -/
abbrev succOf (prog : Prog) (ms1 : State World) (u : X86St) : State World :=
  { ms1 with
    m := { pc := ms1.m.pc + 1, regs := u.r, flags := none, mem := u.mem, mulOverflow := none, xflags := none,
           env := prog.consts ms1.func } }

theorem rtRet_rax (s : X86St) (v : BitVec 64) (ws : List (CtxField × BitVec 64)) : (rtRet s v ws).r 0 = v := by
  change Function.update (Function.update s.r 4 (s.r 4 + 8)) 0 v 0 = v
  exact Function.update_self ..

theorem retFields_real {f : CtxField} (h : f ∈ retFields) : CtxReal abiReal f := by
  simp only [retFields, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> trivial

/-- Two fields, one of them in `retFields`, do not overlap. -/
theorem off_apart {f g : CtxField} (hg : g ∈ retFields) (ne : f ≠ g) :
    abiReal.ctxOff f + 8 ≤ abiReal.ctxOff g ∨ abiReal.ctxOff g + 8 ≤ abiReal.ctxOff f := by
  simp only [retFields, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> cases f <;>
    first
    | exact absurd rfl ne
    | (simp only [abiReal]; omega)

theorem addr_apart {c : BitVec 64} {i j : Nat} (hi : i < 0x100) (hj : j < 0x100)
    (hA : (c + BitVec.ofNat 64 i).toNat + 8 ≤ 2 ^ 64) (hB : (c + BitVec.ofNat 64 j).toNat + 8 ≤ 2 ^ 64)
    (h : i + 8 ≤ j ∨ j + 8 ≤ i) :
    (c + BitVec.ofNat 64 i).toNat + 8 ≤ (c + BitVec.ofNat 64 j).toNat ∨
      (c + BitVec.ofNat 64 j).toNat + 8 ≤ (c + BitVec.ofNat 64 i).toNat := by
  have hc := c.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hA hB ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A field the list does not name keeps its word. -/
theorem fold_other {c : BitVec 64} {m : Memory} {f : CtxField} {ws : List (CtxField × BitVec 64)}
    (bound : ∀ g, CtxReal abiReal g → (c + BitVec.ofNat 64 (abiReal.ctxOff g)).toNat + 8 ≤ 2 ^ 64)
    (hf : CtxReal abiReal f) (hws : ∀ p ∈ ws, p.1 ∈ retFields ∧ f ≠ p.1) :
    (ctxFold c m ws).read64 (c + BitVec.ofNat 64 (abiReal.ctxOff f)) =
      m.read64 (c + BitVec.ofNat 64 (abiReal.ctxOff f)) := by
  refine ctxFold_read (bound f hf) ws m fun p hp => ?_
  obtain ⟨h1, h2⟩ := hws p hp
  have hr := retFields_real h1
  exact ⟨bound _ hr, addr_apart (ctxOff_lt f hf) (ctxOff_lt _ hr) (bound f hf) (bound _ hr) (off_apart h1 h2)⟩

/-- The first field of the list, not named again, has its word. -/
theorem fold_here {c w : BitVec 64} {m : Memory} {f : CtxField} {ws : List (CtxField × BitVec 64)}
    (bound : ∀ g, CtxReal abiReal g → (c + BitVec.ofNat 64 (abiReal.ctxOff g)).toNat + 8 ≤ 2 ^ 64)
    (hf : CtxReal abiReal f) (hws : ∀ p ∈ ws, p.1 ∈ retFields ∧ f ≠ p.1) :
    (ctxFold c m ((f, w) :: ws)).read64 (c + BitVec.ofNat 64 (abiReal.ctxOff f)) = w := by
  unfold ctxFold
  rw [fold_other bound hf hws, Memory.read64_write64_same]

theorem fold_second {c w u : BitVec 64} {m : Memory} {f g : CtxField} {ws : List (CtxField × BitVec 64)}
    (bound : ∀ g, CtxReal abiReal g → (c + BitVec.ofNat 64 (abiReal.ctxOff g)).toNat + 8 ≤ 2 ^ 64)
    (hf : CtxReal abiReal f) (hws : ∀ p ∈ ws, p.1 ∈ retFields ∧ f ≠ p.1) :
    (ctxFold c m ((g, u) :: (f, w) :: ws)).read64 (c + BitVec.ofNat 64 (abiReal.ctxOff f)) = w := by
  change (ctxFold c (m.write64 (c + BitVec.ofNat 64 (abiReal.ctxOff g)) u) ((f, w) :: ws)).read64 _ = w
  exact fold_here bound hf hws

theorem fold_third {c w u v : BitVec 64} {m : Memory} {f g h : CtxField} {ws : List (CtxField × BitVec 64)}
    (bound : ∀ g, CtxReal abiReal g → (c + BitVec.ofNat 64 (abiReal.ctxOff g)).toNat + 8 ≤ 2 ^ 64)
    (hf : CtxReal abiReal f) (hws : ∀ p ∈ ws, p.1 ∈ retFields ∧ f ≠ p.1) :
    (ctxFold c m ((h, v) :: (g, u) :: (f, w) :: ws)).read64 (c + BitVec.ofNat 64 (abiReal.ctxOff f)) = w := by
  change (ctxFold c (m.write64 (c + BitVec.ofNat 64 (abiReal.ctxOff h)) v) ((g, u) :: (f, w) :: ws)).read64 _ = w
  exact fold_second bound hf hws

/-- A call state and the native state at the thunk's entry, in the facts a return uses. -/
structure AtCall (prog : Prog) (ms1 : State World) (t : X86St) : Prop where
  sp : t.r 4 = ms1.m.regs 4 - 8
  mem : t.mem = ms1.m.mem.write64 (ms1.m.regs 4 - 8) (prog.retAddr ms1.func (ms1.m.pc + 1))
  regs : ∀ r, r < 16 → r ≠ 4 → r ≠ 10 → t.r r = ms1.m.regs r
  ctx : ms1.m.regs 15 = ms1.proc.ctxAddr
  lo : ms1.stackLo.toNat + 8 ≤ (ms1.m.regs 4).toNat
  hi : (ms1.m.regs 4).toNat ≤ ms1.stackTop.toNat
  sep : Separated Arch.x86 abiReal ms1

namespace AtCall

variable {prog : Prog} {ms1 : State World} {t : X86St}

theorem bound (A : AtCall prog ms1 t) (g : CtxField) (hg : CtxReal abiReal g) :
    (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff g)).toNat + 8 ≤ 2 ^ 64 := (A.sep.2.2.1 g hg).1

theorem r15 (A : AtCall prog ms1 t) : t.r 15 = ms1.proc.ctxAddr :=
  (A.regs 15 (by decide) (by decide) (by decide)).trans A.ctx

/-- The pushed return address changes no `ctx` word. -/
theorem ctxT (A : AtCall prog ms1 t) {f : CtxField} (hf : CtxReal abiReal f) :
    t.mem.read64 (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)) = ctxWord abiReal ms1 f := by
  obtain ⟨hw, -, hs⟩ := A.sep.2.2.1 f hf
  have h1 := A.lo
  have h2 := A.hi
  rw [A.mem]
  exact read64_ret_write (by omega) hw (by rcases hs with hs | hs <;> omega)

theorem memR (A : AtCall prog ms1 t) (v : BitVec 64) (ws : List (CtxField × BitVec 64)) :
    (rtRet t v ws).mem = ctxFold ms1.proc.ctxAddr t.mem ws := by
  change ctxFold (t.r 15) t.mem ws = _
  rw [A.r15]

theorem reg (A : AtCall prog ms1 t) (v : BitVec 64) (ws : List (CtxField × BitVec 64)) {r : Nat} (h1 : r < 16)
    (h2 : r ≠ 4) (h3 : r ≠ 0) (h4 : r ≠ 10) : (rtRet t v ws).r r = ms1.m.regs r := by
  change Function.update (Function.update t.r 4 (t.r 4 + 8)) 0 v r = _
  rw [Function.update_of_ne h3, Function.update_of_ne h2]
  exact A.regs r h1 h2 h4

theorem regSp (A : AtCall prog ms1 t) (v : BitVec 64) (ws : List (CtxField × BitVec 64)) :
    (rtRet t v ws).r 4 = ms1.m.regs 4 := by
  change Function.update (Function.update t.r 4 (t.r 4 + 8)) 0 v 4 = _
  rw [Function.update_of_ne (by decide), Function.update_self, A.sp]
  simp

/-- A `ctx` field the return does not write is the call's. -/
theorem ctxKept (A : AtCall prog ms1 t) (v : BitVec 64) {ws : List (CtxField × BitVec 64)} {f : CtxField}
    (hf : CtxReal abiReal f) (hws : ∀ p ∈ ws, p.1 ∈ retFields ∧ f ≠ p.1) :
    ctxWord abiReal (succOf prog ms1 (rtRet t v ws)) f = ctxWord abiReal ms1 f := by
  change (rtRet t v ws).mem.read64 _ = _
  rw [A.memR, fold_other A.bound hf hws]
  exact A.ctxT hf

/-- A word apart from the return slot and from every `ctx` word keeps its value. -/
theorem read (A : AtCall prog ms1 t) (v : BitVec 64) {ws : List (CtxField × BitVec 64)}
    (hws : ∀ p ∈ ws, p.1 ∈ retFields) {x : BitVec 64} (hx : x.toNat + 8 ≤ 2 ^ 64)
    (hs : x.toNat + 8 ≤ (ms1.m.regs 4).toNat - 8 ∨ (ms1.m.regs 4).toNat ≤ x.toNat)
    (hc : ∀ f, CtxReal abiReal f →
      x.toNat + 8 ≤ (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat ∨
        (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 ≤ x.toNat) :
    (rtRet t v ws).mem.read64 x = ms1.m.mem.read64 x := by
  have h1 := A.lo
  rw [A.memR, ctxFold_read hx _ _ (fun p hp =>
    ⟨A.bound _ (retFields_real (hws p hp)), hc _ (retFields_real (hws p hp))⟩), A.mem]
  exact read64_ret_write (by omega) hx hs

theorem words (A : AtCall prog ms1 t) (v : BitVec 64) {ws : List (CtxField × BitVec 64)}
    (hws : ∀ p ∈ ws, p.1 ∈ retFields) {a : Nat} (ha : a + 8 ≤ 2 ^ 64)
    (hs : a + 8 ≤ (ms1.m.regs 4).toNat - 8 ∨ (ms1.m.regs 4).toNat ≤ a)
    (hc : ∀ f, CtxReal abiReal f →
      a + 8 ≤ (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat ∨
        (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 ≤ a) :
    Memory.words (rtRet t v ws).mem a = Memory.words ms1.m.mem a := by
  have h1 := A.lo
  rw [A.memR, ctxFold_words ha _ _ (fun p hp =>
    ⟨A.bound _ (retFields_real (hws p hp)), hc _ (retFields_real (hws p hp))⟩), A.mem]
  exact words_ret_write (by omega) ha hs

theorem byte (A : AtCall prog ms1 t) (v : BitVec 64) {ws : List (CtxField × BitVec 64)}
    (hws : ∀ p ∈ ws, p.1 ∈ retFields) {x : BitVec 64}
    (hs : x.toNat + 1 ≤ (ms1.m.regs 4).toNat - 8 ∨ (ms1.m.regs 4).toNat ≤ x.toNat)
    (hc : ∀ f, CtxReal abiReal f →
      x.toNat + 1 ≤ (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat ∨
        (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff f)).toNat + 8 ≤ x.toNat) :
    (rtRet t v ws).mem x = ms1.m.mem x := by
  have h1 := A.lo
  rw [A.memR, ctxFold_byte _ _ (fun p hp =>
    ⟨A.bound _ (retFields_real (hws p hp)), hc _ (retFields_real (hws p hp))⟩), A.mem]
  exact byte_ret_write (by omega) hs

/-- The heap view is the call's: the return writes no word of the young generation. -/
theorem view (A : AtCall prog ms1 t) (v : BitVec 64) {ws : List (CtxField × BitVec 64)}
    (hws : ∀ p ∈ ws, p.1 ∈ retFields) :
    heapView Arch.x86 prog (succOf prog ms1 (rtRet t v ws)) = heapView Arch.x86 prog ms1 := by
  unfold heapView
  congr 1
  funext a
  change (if ms1.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ ((rtRet t v ws).r 13).toNat then
      Memory.words (rtRet t v ws).mem a else _) =
    (if ms1.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (ms1.m.regs 13).toNat then
      Memory.words ms1.m.mem a else _)
  rw [A.reg v ws (by decide) (by decide) (by decide) (by decide)]
  split_ifs with hy
  · have h13 := (ms1.m.regs 13).isLt
    have hhl : (ms1.m.regs 13).toNat ≤ (ctxWord abiReal ms1 .heapLimit).toNat := A.sep.1
    have h1 := A.lo
    have h2 := A.hi
    refine A.words v hws (by omega) (by rcases A.sep.2.1 with h | h <;> omega) fun f hf => ?_
    rcases (A.sep.2.2.1 f hf).2.1 with h | h <;> omega
  · rfl

end AtCall

/-- The entry relation and the call site's facts give `AtCall`. -/
theorem atCall_of {prog : Prog} {row : AbiRow} {c : Callee} {ms1 : State World} {t : X86St}
    (hscr : ∀ r ∈ x86Scratch c, r = 10)
    (csok : CallSiteOk Arch.x86 abiReal prog row c ms1) (sep : Separated Arch.x86 abiReal ms1)
    (hctx : ms1.m.regs Arch.x86.ctxReg = ms1.proc.ctxAddr)
    (hhi : (ms1.m.regs Arch.x86.spReg).toNat ≤ ms1.stackTop.toNat)
    (enter : X86RtEnter prog (x86Scratch c) ms1 t) : AtCall prog ms1 t :=
  { sp := enter.1
    mem := enter.2.1
    regs := fun r h1 h2 h3 => enter.2.2.1 r h1 h2 fun h => h3 (hscr r h)
    ctx := hctx
    lo := csok.1
    hi := hhi
    sep := sep }

set_option maxHeartbeats 1600000 in
/-- **What a return that writes only `rax` and `retFields` satisfies**: every clause of `RowSat` but the row's own effect
(`holds`), for a row that resumes at the next op, reads no x register, keeps none of `rax` and `r10`, and writes the
fields the return writes; whether it collects or not (a collection that moves nothing). -/
theorem ret_row {prog : Prog} {row : AbiRow}
    {signals : Runtime World → World → EntityId → List (Bool × FullVal) → Option FullVal → World → Prop}
    {ms1 : State World} {t : X86St} (A : AtCall prog ms1 t) (v : BitVec 64) (ws : List (CtxField × BitVec 64))
    (tr : Trace) (running : ms1.outcome = .running)
    (chain : row.collects = true →
      GcChain Arch.x86 prog (objRows Arch.x86 obj) ms1.m.pc ms1 ∧ RootsInStack Arch.x86 prog ms1)
    (curIn : row.collects = true → CurRootsInStack Arch.x86 prog ms1.m.pc ms1)
    (hnext : row.resumes = .next) (hliveX : row.liveX ms1.m = 0) (hexh : row.mayExhaust = true)
    (hown : row.sem.ownsMailbox = false)
    (hkept : ∀ r ∈ row.regsKept, r < 16 ∧ r ≠ 4 ∧ r ≠ 0 ∧ r ≠ 10)
    (hws : ∀ p ∈ ws, p.1 ∈ retFields) (hwr : ∀ p ∈ ws, row.ctxWrites p.1 = true)
    (quiet : ∀ w pid, signals R w pid [] none w)
    (holds : RowSem.holds Arch.x86 abiReal prog R row.sem ms1 tr ms1.proc.world (succOf prog ms1 (rtRet t v ws))) :
    RowSat Arch.x86 abiReal prog R signals row ms1 tr (succOf prog ms1 (rtRet t v ws)) := by
  have hlo := A.lo
  have hhi := A.hi
  have hspLt := (ms1.m.regs 4).isLt
  have htopLt := ms1.stackTop.isLt
  have sep := A.sep
  have hv := A.view v hws
  have notW : ∀ f, row.ctxWrites f = false → ∀ p ∈ ws, p.1 ∈ retFields ∧ f ≠ p.1 := by
    intro f hf p hp
    refine ⟨hws p hp, ?_⟩
    rintro rfl
    rw [hwr p hp] at hf
    cases hf
  have notR : ∀ f, f ∉ retFields → ∀ p ∈ ws, p.1 ∈ retFields ∧ f ≠ p.1 := by
    intro f hf p hp
    refine ⟨hws p hp, ?_⟩
    rintro rfl
    exact hf (hws p hp)
  have cwH : ctxWord abiReal (succOf prog ms1 (rtRet t v ws)) .heapLimit = ctxWord abiReal ms1 .heapLimit :=
    A.ctxKept v trivial (notR _ (by decide))
  have cwX : ctxWord abiReal (succOf prog ms1 (rtRet t v ws)) .xExtra = ctxWord abiReal ms1 .xExtra :=
    A.ctxKept v trivial (notR _ (by decide))
  have heap13 : (rtRet t v ws).r 13 = ms1.m.regs 13 := A.reg v ws (by decide) (by decide) (by decide) (by decide)
  have csr : ∀ r ∈ Arch.x86.csrs, (rtRet t v ws).r r = ms1.m.regs r := by
    intro r hr
    simp only [Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact A.reg v ws (by decide) (by decide) (by decide) (by decide)
  -- a stack word at or above SP
  have stackW : ∀ a : BitVec 64, (ms1.m.regs 4).toNat ≤ a.toNat → a.toNat + 8 ≤ ms1.stackTop.toNat →
      (rtRet t v ws).mem.read64 a = ms1.m.mem.read64 a := by
    intro a h1 h2
    refine A.read v hws (by omega) (.inr h1) fun f hf => ?_
    rcases (sep.2.2.1 f hf).2.2 with h | h <;> omega
  -- the roots of a collecting row read the same words
  have readEq : row.collects = true → ∀ l ∈ machRoots Arch.x86 abiReal prog ms1 (ms1.m.pc + 1) 0 row.ctxWrites,
      (succOf prog ms1 (rtRet t v ws)).read l = ms1.read l := by
    intro hcol
    obtain ⟨⟨fs, l0, hrow, ⟨l', hl', hperm⟩, hwalk⟩, roots⟩ := chain hcol
    intro l hl
    simp only [machRoots, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
      List.mem_range] at hl
    rcases hl with ((⟨x, hx, rfl⟩ | ⟨⟨fr, j⟩, hfr, x, hx, rfl⟩) | ⟨f, ⟨hf, hw⟩, rfl⟩) | ⟨i, ⟨hi, -⟩, rfl⟩
    · rw [hl'] at hx
      rcases objRows_roots hrow x (hperm.mem_iff.mp hx) with ⟨r, hr, rfl⟩ | ⟨o, ho, rfl⟩
      · exact csr r hr
      · have hin := curIn hcol o (by rw [hl']; exact hx)
        change (ms1.m.regs 4).toNat + o + 8 ≤ ms1.stackTop.toNat at hin
        have eo : (ms1.m.regs 4 + BitVec.ofNat 64 o).toNat = (ms1.m.regs 4).toNat + o := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        exact stackW (ms1.m.regs 4 + BitVec.ofNat 64 o) (by rw [eo]; omega) (by rw [eo]; omega)
    · have hfrm : fr ∈ ms1.frames := List.fst_mem_of_mem_zipIdx hfr
      obtain ⟨fs', l1, hrow1, l1', hl1', hperm1⟩ := gcWalk_rows hwalk fr hfrm
      have hx' := hx
      rw [hl1'] at hx
      cases hfl : frameLoc Arch.x86 prog ms1 j (fr.sp + BitVec.ofNat 64 Arch.x86.raPush) x with
      | slot a =>
        obtain ⟨hlo', hhi'⟩ := roots (fr, j) hfr x hx' a hfl
        exact stackW a hlo' hhi'
      | reg r =>
        rcases objRows_roots hrow1 x (hperm1.mem_iff.mp hx) with ⟨r', hr, rfl⟩ | ⟨o, ho, rfl⟩
        · have e : r = r' := by
            simp only [frameLoc] at hfl
            split at hfl <;> cases hfl
            rfl
          subst e
          exact csr r hr
        · simp [frameLoc] at hfl
    · have hw' : row.ctxWrites f = false := by simpa using hw
      have hr : CtxReal abiReal f := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> trivial
      exact A.ctxKept v hr (notW f hw')
    · simp at hi
  have binW : BinsSeparated abiReal ms1 → ∀ rc bs, ms1.proc.bins rc = some bs →
      Memory.words (rtRet t v ws).mem (rc + 32) = Memory.words ms1.m.mem (rc + 32) := by
    intro hsep rc bs hb
    obtain ⟨⟨q1, -, q3, q4⟩, -⟩ := hsep rc bs hb
    exact A.words v hws (by omega) (by rcases q3 with q3 | q3 <;> omega)
      fun f hf => by rcases q4 f hf with h | h <;> omega
  refine ⟨?_, running, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    A.reg v ws (r := 15) (by decide) (by decide) (by decide) (by decide), fun r hr => ?_,
    fun f hf hw => .inl (A.ctxKept v hf (notW f hw)), ?_, ?_, ?_⟩
  · rw [hnext]
    exact ⟨rfl, rfl, rfl, rfl, A.regSp v ws⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hkept r hr
    exact A.reg v ws h1 h2 h3 h4
  · intro _ a hin _
    refine .inr (.inl ?_)
    obtain ⟨hin1, hin2⟩ := hin
    change (ms1.m.regs 4).toNat ≤ a at hin1
    have e : (BitVec.ofNat 64 a).toNat = a := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    exact stackW (BitVec.ofNat 64 a) (by rw [e]; exact hin1) (by rw [e]; exact hin2)
  · by_cases hcol : row.collects = true
    · rw [if_pos hcol, hliveX]
      refine ⟨fun _ => ⟨fun l hl x r => ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ?_, fun r hr _ => csr r hr⟩
      · change FullRepr (heapView Arch.x86 prog (succOf prog ms1 (rtRet t v ws)))
          ((succOf prog ms1 (rtRet t v ws)).read l) x
        rw [hv, readEq hcol l hl]; exact r
      · change WordsKeep (heapView Arch.x86 prog ms1) (heapView Arch.x86 prog (succOf prog ms1 (rtRet t v ws))) _ _
        rw [hv]; exact wordsKeep_refl _ _
      · change WordsKeep (heapView Arch.x86 prog ms1) (heapView Arch.x86 prog (succOf prog ms1 (rtRet t v ws))) _ _
        rw [hv]; exact wordsKeep_refl _ _
      · change WordsKeep (heapView Arch.x86 prog ms1) (heapView Arch.x86 prog (succOf prog ms1 (rtRet t v ws))) _ _
        rw [hv]; exact wordsKeep_refl _ _
      · change WordsKeep (heapView Arch.x86 prog ms1) (heapView Arch.x86 prog (succOf prog ms1 (rtRet t v ws))) _ _
        rw [hv]; exact wordsKeep_refl _ _
      · intro k hk; exact absurd hk (show ¬ k < 0 - abiReal.xRegs by omega)
      · exact ⟨id, fun _ _ => rfl, fun l hl _ => readEq hcol l hl⟩
    · rw [if_neg hcol]
      refine ⟨csr, rfl, fun _ => ⟨fun w x r => ?_, fun _ _ h => h⟩, rfl, rfl, fun _ => ?_, fun _ => ?_⟩
      · rw [hv]; exact r
      · change ms1.proc.mailbox.take ms1.proc.mailbox.length = _
        exact List.take_length
      · rw [hv]
        exact ⟨fun _ _ h => h, fun _ bs h => ⟨bs, h, List.prefix_refl _⟩, rfl⟩
  · refine ⟨ms1.proc.world, holds, ?_, ⟨rfl, .inl rfl, fun _ h => h⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_pos ⟨hexh, hown⟩]
      refine ⟨[], none, quiet _ _, ?_, le_refl _, ?_, ?_⟩
      · change List.Forall₂ _ (ms1.proc.mailbox.drop ms1.proc.mailbox.length) _
        rw [List.drop_length, List.map_nil]; exact List.Forall₂.nil
      · change ms1.proc.mbox.ctl =
          (ms1.proc.mbox.arrive (ms1.proc.mailbox.drop ms1.proc.mailbox.length) _).ctl
        rw [List.drop_length]; rfl
      · change ms1.proc.pendingExit = _
        cases ms1.proc.pendingExit <;> rfl
    · rintro ⟨hs1, hs2, hs3, hs4, hs5⟩
      refine ⟨?_, ?_, ?_, ?_, by rw [cwH]; exact hs5⟩
      · change ((rtRet t v ws).r 13).toNat ≤ (ctxWord abiReal (succOf prog ms1 (rtRet t v ws)) .heapLimit).toNat
        rw [heap13, cwH]; exact hs1
      · change _ ∨ (ctxWord abiReal (succOf prog ms1 (rtRet t v ws)) .heapLimit).toNat ≤ _
        rw [cwH]; exact hs2
      · intro f hf
        obtain ⟨a1, a2, a3⟩ := hs3 f hf
        refine ⟨a1, ?_, a3⟩
        change _ ∨ (ctxWord abiReal (succOf prog ms1 (rtRet t v ws)) .heapLimit).toNat ≤ _
        rw [cwH]; exact a2
      · change _ ≤ ((rtRet t v ws).r 13).toNat
        rw [heap13]; exact hs4
    · rintro _ ⟨hin, hsep⟩
      refine ⟨fun a x hx => ?_, fun a ha => ?_⟩
      · obtain ⟨w1, -, w3, w4, -⟩ := hsep a (by rw [hx]; rfl)
        change Memory.words (rtRet t v ws).mem a = some x
        rw [A.words v hws w1 (by rcases w3 with w3 | w3 <;> omega) w4]
        exact hin a x hx
      · obtain ⟨w1, w2, w3, w4⟩ := hsep a ha
        refine ⟨w1, ?_, w3, w4⟩
        change _ ∨ (ctxWord abiReal (succOf prog ms1 (rtRet t v ws)) .heapLimit).toNat ≤ a
        rw [cwH]; exact w2
    · rintro _ ⟨hin, hsep⟩
      have ra : ∀ a len, RangeApart abiReal ms1 a len →
          RangeApart abiReal (succOf prog ms1 (rtRet t v ws)) a len := by
        rintro a len ⟨r1, r2, r3, r4⟩
        refine ⟨r1, ?_, r3, r4⟩
        change _ ∨ (ctxWord abiReal (succOf prog ms1 (rtRet t v ws)) .heapLimit).toNat ≤ a
        rw [cwH]; exact r2
      have wd := binW hsep
      refine ⟨fun rc bs hb => ?_, fun rc bs hb => ?_⟩
      · obtain ⟨d, hd, hbytes⟩ := hin rc bs hb
        refine ⟨d, (wd rc bs hb).trans hd, fun i hi => ?_⟩
        obtain ⟨-, hpay⟩ := hsep rc bs hb
        obtain ⟨p1, -, p3, p4⟩ := hpay d hd
        have e : (BitVec.ofNat 64 (d.toNat + i)).toNat = d.toNat + i := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        change (rtRet t v ws).mem _ = _
        rw [A.byte v hws (by rw [e]; rcases p3 with p3 | p3 <;> omega)
          (fun f hf => by rw [e]; rcases p4 f hf with h | h <;> omega)]
        exact hbytes i hi
      · obtain ⟨h1, h2⟩ := hsep rc bs hb
        exact ⟨ra _ _ h1, fun d hd => ra _ _ (h2 d ((wd rc bs hb).symm.trans hd))⟩
    · intro hpl j hj _
      left
      obtain ⟨pin, -, hc⟩ := hpl
      have hsl := ms1.stackLo.isLt
      have e : (ctxWord abiReal ms1 .xExtra + BitVec.ofNat 64 (8 * j)).toNat =
          (ctxWord abiReal ms1 .xExtra).toNat + 8 * j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * j) (by omega),
          Nat.mod_eq_of_lt (by omega)]
      unfold xExtraWord
      rw [cwX]
      exact A.read v hws (by rw [e]; omega) (.inl (by rw [e]; omega)) fun f hf => by
        rcases hc f hf with h | h
        · right; rw [e]; omega
        · left; rw [e]; omega
    · rintro ⟨⟨pin, young, ctxs, offs, bins⟩, bsep⟩
      have wd := binW bsep
      refine ⟨by rw [cwX]; exact pin, by rw [cwX, cwH]; exact young,
        fun f hf => by rw [cwX]; exact ctxs f hf, fun a x hx => by rw [cwX]; exact offs a x hx,
        fun rc bs hb => ?_⟩
      obtain ⟨r1, r2⟩ := bins rc bs hb
      exact ⟨by rw [cwX]; exact r1, fun d hd => by rw [cwX]; exact r2 d ((wd rc bs hb).symm.trans hd)⟩
    · rintro ⟨pin, young, ctxs⟩
      exact ⟨by rw [cwX]; exact pin, by rw [cwX, cwH]; exact young,
        fun f hf => by rw [cwX]; exact ctxs f hf⟩
    · intro h; exact (congrArg (fun x : BitVec 64 => x.toNat % 8) heap13).trans h

/-- `ret_row` as `THUNK-RETURN`'s return clause: the native return stands at the call's next op, its registers and memory
the successor's. -/
theorem ret_return {prog : Prog} {tbl : AbiTable World} {c : Callee} {ms1 : State World} {t : X86St}
    (A : AtCall prog ms1 t) (v : BitVec 64) (ws : List (CtxField × BitVec 64)) (out tr : Trace)
    (hnext : (tbl.row c).resumes = .next) (same : eraseInternalEvents out = eraseInternalEvents tr)
    (sat : RowSat Arch.x86 abiReal prog R tbl.signals (tbl.row c) ms1 tr (succOf prog ms1 (rtRet t v ws))) :
    X86RtReturn abiReal prog R tbl c ms1 out ⟨rtRet t v ws, ms1.proc.world⟩ := by
  refine ⟨tr, _, sat, same, rfl, fun h => h, ?_⟩
  rw [hnext]
  refine ⟨?_, ?_⟩
  · change (t.mem.read64 (t.r 4)).toNat = (prog.retAddr ms1.func (ms1.m.pc + 1)).toNat
    rw [A.mem, A.sp, Memory.read64_write64_same]
  · exact { tracked := fun _ _ => rfl
            cmp := fun _ _ h => by simp at h
            mem := rfl
            overflow := fun _ h => by simp at h
            xflags := fun _ h => by simp at h }

/-! ## The model -/

/-- At the thunk entry of a relocation of the object to `S`. -/
def AtSym (obj : Image) (S : String) (s : X86St) : Prop := ∃ off, s.pc = externPc off ∧ RelocAtX86 obj.relocs off S

theorem atSym_callee {S : String} {c : Callee} {off : Nat} {s : X86St} (lo : LiveObj obj xr) (h : AtSym obj S s)
    (hpc : s.pc = externPc off) (hrel : RelocAtX86 obj.relocs off (x86CalleeSym c)) : x86CalleeSym c = S := by
  obtain ⟨off', hpc', hrel'⟩ := h
  rw [hpc] at hpc'
  obtain rfl := externPc_inj hpc'
  exact lo.relocSym hrel hrel'

/-- No entry is of two symbols. -/
theorem atSym_unique {S T : String} {s : X86St} (lo : LiveObj obj xr) (h : AtSym obj S s) (h' : AtSym obj T s) :
    S = T := by
  obtain ⟨off, hpc, hrel⟩ := h
  obtain ⟨off', hpc', hrel'⟩ := h'
  rw [hpc] at hpc'
  obtain rfl := externPc_inj hpc'
  exact lo.relocSym hrel hrel'

/-- The word of `ctx` field `f` at the native state. -/
def ctxAt (s : X86St) (f : CtxField) : BitVec 64 := s.mem.read64 (s.r 15 + BitVec.ofNat 64 (abiReal.ctxOff f))

/-- `raise`'s `ctx` writes: none for class 0 (beamrt keeps the recorded exception), else the class, the reason and an
empty trace. -/
def raiseWs (s : X86St) : List (CtxField × BitVec 64) :=
  if s.r 6 = 0 then []
  else [(.excClass, s.r 6), (.excReason, s.r 2), (.excTrace, BitVec.ofNat 64 termNil.toNat)]

def raiseRet (s : X86St) : X86St := rtRet s theNonValue (raiseWs s)

/-- The frame in `r10`, rounded up to 16. -/
def growBytes (s : X86St) : Nat := ((s.r 10).toNat + 15) / 16 * 16

/-- The reservation has room for the frame: beamrt's test, with `stack_lo` read off `ctx.x_extra` (`LimitOk`: the
overflow buffer's 1,920 bytes end at the stack's low end). -/
def GrowRoom (s : X86St) : Prop :=
  (ctxAt s .xExtra).toNat + 1920 + 18544 + 16 + growBytes s ≤ (ctxAt s .stackLimit).toNat

def growRet (s : X86St) : X86St :=
  rtRet s (s.r 0) [(.stackLimit, ctxAt s .stackLimit - BitVec.ofNat 64 (growBytes s))]

/-- What the oracle answers to `monotonic_time/1`: `error:badarg` for the unit `0`, else the reading 7. -/
def monoOut : FullVal → BifOutcome
  | .int 0 => .raised badargExc
  | _ => .returned (.int 7)

theorem monoOut_cases (v : FullVal) : monoOut v = .returned (.int 7) ∨ monoOut v = .raised badargExc := by
  unfold monoOut; split <;> simp

/-- The return of `beamrt_call_bif_direct` with `monotonic_time/1`'s answer. -/
def directRet (s : X86St) : BifOutcome → X86St
  | .returned _ => rtRet s (BitVec.ofNat 64 (encodeSmall 7).toNat) []
  | .raised _ => rtRet s theNonValue [(.excClass, BitVec.ofNat 64 2), (.excReason, badargWord)]

/-- The runtime runs the direct call: its key names `erlang:monotonic_time/1` and the argument is an immediate. -/
def Direct (obj : Image) (s : X86St) : Prop :=
  AtSym obj bifSym s ∧ ∃ p : Nat × Nat × FullVal,
    directBifKey obj (s.r 6).toNat = some (p.1, p.2.1, 1) ∧ obj.atoms[p.1]? = some "erlang" ∧
      obj.atoms[p.2.1]? = some "monotonic_time" ∧ FullRepr emptyView (s.r 2) p.2.2

open Classical in
noncomputable def directCall (obj : Image) (s : X86St) : Option BifCall :=
  if h : Direct obj s then some ⟨h.2.choose.1, h.2.choose.2.1, [h.2.choose.2.2]⟩ else none

theorem direct_spec {s : X86St} {call : BifCall} (h : directCall obj s = some call) :
    ∃ hd : Direct obj s, call = ⟨hd.2.choose.1, hd.2.choose.2.1, [hd.2.choose.2.2]⟩ := by
  unfold directCall at h
  split at h
  · rename_i hd
    exact ⟨hd, (Option.some.inj h).symm⟩
  · cases h

/-- **The ABI**: `liveAbi`'s calls, and the returns from `raise`, from a direct `monotonic_time/1` and from a stack growth
with room; a growth without room ends the process; the instance stops at the other thunk entries. -/
noncomputable def retAbi {World : Type} (obj : Image) (xr : Nat) : EventABI X86St World where
  definingModule _ := 0
  bifAt s := match liveCall obj s with
    | some call => some call
    | none => directCall obj s
  resumeBif s out t := (AtApply obj s ∧ t = popRet xr s out) ∨ (AtSym obj bifSym s ∧ t = directRet s out)
  gcAt s words t := words = 0 ∧ ((AtYield obj s ∧ t = yieldRet s) ∨ (AtSym obj raiseSym s ∧ t = raiseRet s) ∨
    (AtSym obj growSym s ∧ GrowRoom s ∧ t = growRet s))
  exitAt := landingExit
  returnAt := landingReturn
  otherEvent _ _ _ _ _ := False
  failStopAt s := (∃ off sym, s.pc = externPc off ∧ RelocAtX86 obj.relocs off sym) ∧
    liveCall obj s = none ∧ directCall obj s = none ∧ ¬ AtYield obj s ∧ ¬ AtSym obj raiseSym s ∧ ¬ AtSym obj growSym s
  envEndAt s _ e := e = .stackExhausted ∧ AtSym obj growSym s ∧ ¬ GrowRoom s

/-- The runtime: `LiveRt`, and `monotonic_time` answers `monoOut`. -/
structure RetRt {World : Type} (obj : Image) (R : Runtime World) : Prop extends LiveRt obj R where
  mono : ∀ w req, obj.atoms[req.funAtom]? = some "monotonic_time" →
    R.invokeBif w req = (monoOut (req.args.headD .nil), w)

/-- `monotonic_time/1` is no pure BIF: the runtime asks its oracle. -/
theorem bifStep_mono (rt : RetRt obj R) {m f : Nat} (hm : obj.atoms[m]? = some "erlang")
    (hf : obj.atoms[f]? = some "monotonic_time") (w : World) (cm : Nat) (v : FullVal) :
    R.bifStep w cm m f [v] =
      (monoOut v, w, [(BifRequest.at R.atoms cm m f [v]).event (monoOut v)]) := by
  have hp : pureBif R.atomNames m f [v].length = none := by
    rw [rt.names]
    change pureBif obj.atoms m f 1 = none
    unfold pureBif
    rw [hm, hf]
    decide
  have ht : pureTyped R.atomNames m f [v].length = none := by
    rw [rt.names]
    change pureTyped obj.atoms m f 1 = none
    unfold pureTyped
    rw [hm, hf]
    decide
  have hi := rt.mono w (BifRequest.at R.atoms cm m f [v]) hf
  unfold Runtime.bifStep
  rw [pureOutcome_eq_none hp (pureArith_of_arity (by simp)) ht]
  change ((R.invokeBif w (BifRequest.at R.atoms cm m f [v])).1, (R.invokeBif w (BifRequest.at R.atoms cm m f [v])).2,
    [(BifRequest.at R.atoms cm m f [v]).event (R.invokeBif w (BifRequest.at R.atoms cm m f [v])).1]) = _
  rw [hi] <;> rfl

/-! ## The three rows -/

section rows

variable {prog : Prog} {tbl : AbiTable World} {ms1 : State World} {t : X86St}

/-- **`Raise` returns**: `THE_NON_VALUE`, the exception recorded or, for class 0, kept. -/
theorem raise_return (hp : ProgOfImage Arch.x86 obj noLiterals bootRetBV prog tbl) (A : AtCall prog ms1 t)
    (running : ms1.outcome = .running) :
    X86RtReturn abiReal prog R tbl (.rt .Raise) ms1 [.evGcSafepoint 0] ⟨raiseRet t, ms1.proc.world⟩ := by
  have htbl := hp.table
  subst htbl
  have r6 : t.r 6 = ms1.m.regs 6 := A.regs 6 (by decide) (by decide) (by decide)
  have r2 : t.r 2 = ms1.m.regs 2 := A.regs 2 (by decide) (by decide) (by decide)
  have hws : ∀ p ∈ raiseWs t, p.1 ∈ retFields := by
    unfold raiseWs
    split
    · simp
    · simp [retFields]
  refine ret_return A theNonValue (raiseWs t) _ [] rfl rfl (ret_row (obj := obj) A _ _ [] running
    (fun h => Bool.noConfusion (show false = true from h))
    (fun h => Bool.noConfusion (show false = true from h)) rfl rfl rfl rfl (fun r hr => absurd hr List.not_mem_nil) hws ?_
    (fun w _ => Spec.Runtime.Fetches.done w) ?_)
  · unfold raiseWs
    split
    · simp
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> rfl
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · exact rtRet_rax t theNonValue (raiseWs t)
    · change if ms1.m.regs 6 = 0 then _ else _
      by_cases h0 : ms1.m.regs 6 = 0
      · have e : raiseWs t = [] := by unfold raiseWs; rw [r6, if_pos h0]
        rw [if_pos h0, e]
        exact ⟨A.ctxKept _ trivial (by simp), A.ctxKept _ trivial (by simp), A.ctxKept _ trivial (by simp)⟩
      · have e : raiseWs t = [(.excClass, ms1.m.regs 6), (.excReason, ms1.m.regs 2),
            (.excTrace, BitVec.ofNat 64 termNil.toNat)] := by
          unfold raiseWs; rw [r6, r2, if_neg h0]
        rw [if_neg h0, e]
        refine ⟨?_, ?_, ?_⟩
        · change (rtRet t theNonValue [(.excClass, ms1.m.regs 6), (.excReason, ms1.m.regs 2),
              (.excTrace, BitVec.ofNat 64 termNil.toNat)]).mem.read64 _ = ms1.m.regs 6
          rw [A.memR]
          exact fold_here A.bound trivial (by simp [retFields])
        · change (rtRet t theNonValue [(.excClass, ms1.m.regs 6), (.excReason, ms1.m.regs 2),
              (.excTrace, BitVec.ofNat 64 termNil.toNat)]).mem.read64 _ = ms1.m.regs 2
          rw [A.memR]
          exact fold_second A.bound trivial (by simp [retFields])
        · change (rtRet t theNonValue [(.excClass, ms1.m.regs 6), (.excReason, ms1.m.regs 2),
              (.excTrace, BitVec.ofNat 64 termNil.toNat)]).mem.read64 _ = _
          rw [A.memR]
          exact fold_third A.bound trivial (by simp)

/-- The frame the call passes in `r10`. -/
theorem grow_frame (hc : tbl.calleeAt prog ms1.func ms1.m.pc = some .grow)
    (enter : X86RtEnter prog (x86Scratch .grow) ms1 t) :
    ∃ frame, prog.opAt ms1.func ms1.m.pc = some (.GrowStack frame) ∧ (t.r 10).toNat = frame.val := by
  rcases calleeAt_cases hc with ⟨_, _, _, h⟩ | ⟨frame, hop, -⟩ | ⟨_, _, _, _, _, h⟩
  · cases h
  · refine ⟨frame, hop, ?_⟩
    rw [enter.2.2.2 frame hop, BitVec.toNat_ofNat]
    have : frame.val < 2 ^ 32 := by scalar_tac
    omega
  · cases h

theorem ctxAt_eq (A : AtCall prog ms1 t) {f : CtxField} (hf : CtxReal abiReal f) :
    ctxAt t f = ctxWord abiReal ms1 f := by
  unfold ctxAt
  rw [A.r15]
  exact A.ctxT hf

/-- `GrowRoom` is the row's test: the frame fits above the guard. -/
theorem growRoom_iff (A : AtCall prog ms1 t) (limit : LimitOk abiReal ms1) :
    GrowRoom t ↔ ms1.stackLo.toNat + abiReal.stackGuard + 16 + growBytes t ≤ (ctxWord abiReal ms1 .stackLimit).toNat := by
  have hx : (ctxWord abiReal ms1 .xExtra).toNat + 8 * 240 = ms1.stackLo.toNat := limit.2
  have hg : abiReal.stackGuard = 18544 := rfl
  unfold GrowRoom
  rw [ctxAt_eq A (f := .xExtra) trivial, ctxAt_eq A (f := .stackLimit) trivial, hg]
  omega

/-- **`GrowStack` returns** where the reservation has room: `ctx.stack_limit` lower by the rounded frame, still above the
guard. -/
theorem grow_return (hp : ProgOfImage Arch.x86 obj noLiterals bootRetBV prog tbl) (A : AtCall prog ms1 t)
    (running : ms1.outcome = .running) (hc : tbl.calleeAt prog ms1.func ms1.m.pc = some .grow)
    (enter : X86RtEnter prog (x86Scratch .grow) ms1 t) (limit : LimitOk abiReal ms1) (room : GrowRoom t) :
    X86RtReturn abiReal prog R tbl .grow ms1 [.evGcSafepoint 0] ⟨growRet t, ms1.proc.world⟩ := by
  obtain ⟨frame, hop, h10⟩ := grow_frame hc enter
  have fits := (growRoom_iff A limit).mp room
  have htbl := hp.table
  subst htbl
  refine ret_return A (t.r 0) _ _ [] rfl rfl (ret_row (obj := obj) A _ _ [] running
    (fun h => Bool.noConfusion (show false = true from h))
    (fun h => Bool.noConfusion (show false = true from h)) rfl rfl rfl rfl ?_ (by simp [retFields]) ?_
    (fun w _ => Spec.Runtime.Fetches.done w) ?_)
  · change ∀ r ∈ [7, 6, 2, 1, 8, 9, 13, 14], _
    decide
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    rfl
  · have new : ctxWord abiReal (succOf prog ms1 (rtRet t (t.r 0)
          [(.stackLimit, ctxAt t .stackLimit - BitVec.ofNat 64 (growBytes t))])) .stackLimit =
        ctxWord abiReal ms1 .stackLimit - BitVec.ofNat 64 (growBytes t) := by
      change (rtRet t (t.r 0)
        [(.stackLimit, ctxAt t .stackLimit - BitVec.ofNat 64 (growBytes t))]).mem.read64 _ = _
      rw [A.memR, ← ctxAt_eq A (f := .stackLimit) trivial]
      exact fold_here A.bound trivial (by simp)
    have hL := (ctxWord abiReal ms1 .stackLimit).isLt
    have eb : growBytes t = (frame.val + 15) / 16 * 16 := by unfold growBytes; rw [h10]
    have low : (ctxWord abiReal ms1 .stackLimit - BitVec.ofNat 64 (growBytes t)).toNat =
        (ctxWord abiReal ms1 .stackLimit).toNat - growBytes t := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    refine ⟨rfl, rfl, frame, hop, ?_, ?_⟩
    · rw [new, low, ← eb]; omega
    · rw [new, low]; omega

/-- **A growth without room is `StackExit`.** -/
theorem grow_exit (A : AtCall prog ms1 t) (running : ms1.outcome = .running)
    (hc : tbl.calleeAt prog ms1.func ms1.m.pc = some .grow)
    (csok : CallSiteOk Arch.x86 abiReal prog (tbl.row .grow) .grow ms1)
    (enter : X86RtEnter prog (x86Scratch .grow) ms1 t) (limit : LimitOk abiReal ms1) (full : ¬ GrowRoom t) :
    ∃ tr, MachEv.StackExit Arch.x86 abiReal prog tbl ms1 tr := by
  obtain ⟨frame, hop, h10⟩ := grow_frame hc enter
  rw [growRoom_iff A limit] at full
  have eb : growBytes t = (frame.val + 15) / 16 * 16 := by unfold growBytes; rw [h10]
  exact ⟨_, running, hc, csok, ⟨frame, hop, by rw [← eb]; omega⟩, rfl⟩

/-- **A direct `monotonic_time/1` returns**: the oracle's answer, in `rax` or in the exception words. -/
theorem direct_return (rt : RetRt obj R) (hp : ProgOfImage Arch.x86 obj noLiterals bootRetBV prog tbl)
    (A : AtCall prog ms1 t) (running : ms1.outcome = .running)
    (chain : (tbl.row (.thunk .bifDirect)).collects = true →
      GcChain Arch.x86 prog (objRows Arch.x86 obj) ms1.m.pc ms1 ∧ RootsInStack Arch.x86 prog ms1)
    (curIn : (tbl.row (.thunk .bifDirect)).collects = true → CurRootsInStack Arch.x86 prog ms1.m.pc ms1)
    {m f : Nat} {v : FullVal} (key : directBifKey obj (t.r 6).toNat = some (m, f, 1))
    (hm : obj.atoms[m]? = some "erlang") (hf : obj.atoms[f]? = some "monotonic_time")
    (arg : FullRepr emptyView (t.r 2) v) :
    X86RtReturn abiReal prog R tbl (.thunk .bifDirect) ms1
      [(BifRequest.at R.atoms 0 m f [v]).event (monoOut v)] ⟨directRet t (monoOut v), ms1.proc.world⟩ := by
  have htbl := hp.table
  subst htbl
  have r6 : t.r 6 = ms1.m.regs 6 := A.regs 6 (by decide) (by decide) (by decide)
  have r2 : t.r 2 = ms1.m.regs 2 := A.regs 2 (by decide) (by decide) (by decide)
  have nm : prog.atomName m = "erlang" := by rw [hp.atomName, List.getD_eq_getElem?_getD, hm]; rfl
  have nf : prog.atomName f = "monotonic_time" := by rw [hp.atomName, List.getD_eq_getElem?_getD, hf]; rfl
  -- the row's effect, given what the return leaves for the outcome
  have effect : ∀ s' : State World,
      (match monoOut v with
        | .returned x => FullRepr (heapView Arch.x86 prog s') (s'.m.regs Arch.x86.retReg) x
        | .raised e => s'.m.regs Arch.x86.retReg = theNonValue ∧ ExcOf Arch.x86 abiReal prog s' e) →
      RowSem.holds Arch.x86 abiReal prog R .bifDirect ms1 [(BifRequest.at R.atoms 0 m f [v]).event (monoOut v)]
        ms1.proc.world s' := by
    intro s' h
    refine ⟨m, f, 1, [v], monoOut v, ?_, by decide, ?_, ?_, ?_, h⟩
    · change prog.bifOfKey (ms1.m.regs 6).toNat = _
      rw [hp.bifOfKey, ← r6]; exact key
    · unfold F0BifCall
      exact Or.inl (by rw [nm, nf, List.length_singleton]; decide)
    · refine List.Forall₂.cons ?_ List.Forall₂.nil
      change FullRepr _ (ms1.m.regs 2) v
      rw [← r2]; exact arg.mono (emptyView_le _ hp.literals)
    · exact (bifStep_callerMod _ _ 0 _).trans (bifStep_mono rt hm hf _ _ _)
  rcases monoOut_cases v with ho | ho
  · have hret : directRet t (monoOut v) = rtRet t (BitVec.ofNat 64 (encodeSmall 7).toNat) [] := by rw [ho]; rfl
    rw [hret]
    refine ret_return A _ _ _ _ rfl rfl (ret_row (obj := obj) A _ _ _ running chain curIn rfl rfl rfl rfl
      (fun r hr => absurd hr List.not_mem_nil) (by simp) (by simp) (fun w _ => Spec.Runtime.Fetches.done w)
      (effect _ ?_))
    rw [ho]
    change FullRepr _ ((rtRet t (BitVec.ofNat 64 (encodeSmall 7).toNat) []).r 0) _
    rw [rtRet_rax]
    exact fullRepr_small (by unfold IsFixnum fixMin fixMax; norm_num)
  · have hret : directRet t (monoOut v) =
        rtRet t theNonValue [(.excClass, BitVec.ofNat 64 2), (.excReason, badargWord)] := by rw [ho]; rfl
    rw [hret]
    refine ret_return A _ _ _ _ rfl rfl (ret_row (obj := obj) A _ _ _ running chain curIn rfl rfl rfl rfl
      (fun r hr => absurd hr List.not_mem_nil) (by simp [retFields]) ?_ (fun w _ => Spec.Runtime.Fetches.done w)
      (effect _ ?_))
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl
    · rw [ho]
      refine ⟨?_, ?_, ?_, rfl⟩
      · exact rtRet_rax t theNonValue [(.excClass, BitVec.ofNat 64 2), (.excReason, badargWord)]
      · change abiReal.excClassOf ((rtRet t theNonValue
          [(.excClass, BitVec.ofNat 64 2), (.excReason, badargWord)]).mem.read64
          (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff .excClass))) = _
        have here := fold_here (m := t.mem) (w := BitVec.ofNat 64 2) (f := .excClass) (ws := [(.excReason, badargWord)])
          A.bound trivial (by simp [retFields])
        rw [A.memR]
        exact (congrArg abiReal.excClassOf here).trans rfl
      · change FullRepr _ ((rtRet t theNonValue
          [(.excClass, BitVec.ofNat 64 2), (.excReason, badargWord)]).mem.read64
          (ms1.proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff .excReason))) _
        have second := fold_second (m := t.mem) (w := badargWord) (u := BitVec.ofNat 64 2) (f := .excReason)
          (g := .excClass) (ws := []) A.bound trivial (by simp)
        rw [A.memR, second]
        exact fullRepr_atom (by decide)

end rows

/-! ## The clause -/

theorem atApply_sym {s : X86St} (h : AtApply obj s) : AtSym obj applySym s := h

theorem atYield_sym {s : X86St} (h : AtYield obj s) : AtSym obj yieldSym s := h

theorem bifAt_live {s : X86St} {call : BifCall} (h : liveCall obj s = some call) :
    (retAbi (World := World) obj xr).bifAt s = some call := by
  change (match liveCall obj s with
    | some call => some call
    | none => directCall obj s) = _
  rw [h]

theorem bifAt_direct {s : X86St} {call : BifCall} (h : liveCall obj s = none) (hd : directCall obj s = some call) :
    (retAbi (World := World) obj xr).bifAt s = some call := by
  change (match liveCall obj s with
    | some call => some call
    | none => directCall obj s) = _
  rw [h]
  exact hd

/-- A marked call that resumes on every answer has an edge. -/
theorem ret_bifEdge {s : X86St} {call : BifCall} (w : World)
    (h : (retAbi (World := World) obj xr).bifAt s = some call)
    (resumes : ∀ out, ∃ t, (retAbi (World := World) obj xr).resumeBif s out t) :
    ∃ out v, EventEdge (x86LTSR obj.text obj.relocs dataAddr) (retAbi obj xr) R
      (x86RedsBackend obj.text) obj.redsSites ⟨s, w⟩ out v := by
  obtain ⟨t, ht⟩ := resumes (R.bifStep w 0 call.modAtom call.funAtom call.args).1
  exact ⟨_, ⟨t, (R.bifStep w 0 call.modAtom call.funAtom call.args).2.1⟩,
    EventEdge.bif (I := x86LTSR obj.text obj.relocs dataAddr) (abi := retAbi obj xr) (runtime := R)
      (reds := x86RedsBackend obj.text) (costs := obj.redsSites) (world := w)
      (outcome := (R.bifStep w 0 call.modAtom call.funAtom call.args).1)
      (trace := (R.bifStep w 0 call.modAtom call.funAtom call.args).2.2) h rfl ht⟩

/-- **`THUNK-RETURN`'s clause** at one call site, on `retAbi`: the calls `liveAbi` returns from are `live_thunk`'s; the
other three are the rows above. -/
theorem ret_thunk (lo : LiveObj obj xr) (rt : RetRt obj R) (prog : Prog) (tbl : AbiTable World)
    (hp : ProgOfImage Arch.x86 obj noLiterals bootRetBV prog tbl)
    (c : Callee) (off : Nat) (hrel : RelocAtX86 obj.relocs off (x86CalleeSym c))
    (t : X86St) (ms1 : State World) (hpc : t.pc = externPc off)
    (running : ms1.outcome = .running) (hc : tbl.calleeAt prog ms1.func ms1.m.pc = some c)
    (csok : CallSiteOk Arch.x86 abiReal prog (tbl.row c) c ms1)
    (pre : (tbl.row c).sem.pre Arch.x86 abiReal prog ms1)
    (sep : Separated Arch.x86 abiReal ms1) (hctx : ms1.m.regs Arch.x86.ctxReg = ms1.proc.ctxAddr)
    (limit : LimitOk abiReal ms1)
    (hlo : ms1.stackLo.toNat ≤ (ms1.m.regs Arch.x86.spReg).toNat)
    (hhi : (ms1.m.regs Arch.x86.spReg).toNat ≤ ms1.stackTop.toNat)
    (chain : (tbl.row c).collects = true →
      GcChain Arch.x86 prog (objRows Arch.x86 obj) ms1.m.pc ms1 ∧ RootsInStack Arch.x86 prog ms1)
    (curIn : (tbl.row c).collects = true → CurRootsInStack Arch.x86 prog ms1.m.pc ms1)
    (inm : InMem abiReal prog ms1)
    (enter : X86RtEnter prog (x86Scratch c) ms1 t) :
    (∀ out v, EventEdge (x86LTSR obj.text obj.relocs dataAddr) (retAbi obj xr) R
        (x86RedsBackend obj.text) obj.redsSites ⟨t, ms1.proc.world⟩ out v →
      X86RtReturn abiReal prog R tbl c ms1 out v) ∧
    (∀ value, ¬ (retAbi (World := World) obj xr).returnAt t value) ∧
    (∀ out final, EventFinal (retAbi obj xr) ⟨t, ms1.proc.world⟩ out final →
      ∃ last, MachEv.Ends Arch.x86 abiReal prog tbl ms1 last final ∧
        eraseInternalEvents last = eraseInternalEvents out) ∧
    ((∃ out v, EventEdge (x86LTSR obj.text obj.relocs dataAddr) (retAbi obj xr) R
        (x86RedsBackend obj.text) obj.redsSites ⟨t, ms1.proc.world⟩ out v) ∨
      (∃ out final, EventFinal (retAbi obj xr) ⟨t, ms1.proc.world⟩ out final) ∨
        (retAbi (World := World) obj xr).failStopAt t ∨
        ∃ e, (retAbi obj xr).envEndAt t ms1.proc.world e) ∧
    ((retAbi obj xr).envEndAt t ms1.proc.world .stackExhausted → c = .grow ∧
      ∃ tr, MachEv.StackExit Arch.x86 abiReal prog tbl ms1 tr) := by
  have notLanding : t.pc ≠ bootRetNat := by
    rw [hpc]; unfold externPc bootRetNat; omega
  have noSite : obj.redsSites t.pc = none := by rw [hpc]; exact lo.noSite off
  have scr : ∀ r ∈ x86Scratch c, r = 10 := by
    intro r hr
    cases c <;> simp [x86Scratch] at hr
    exact hr
  have A : AtCall prog ms1 t := atCall_of scr csok sep hctx hhi enter
  have growCallee : AtSym obj growSym t → c = .grow := by
    intro hg
    rcases x86CalleeSym_grow_inj c (atSym_callee lo hg hpc hrel) with h | h
    · exact h
    · have htbl := hp.table
      subst htbl h
      exact (show False from pre).elim
  have live := live_thunk (dataAddr := dataAddr) (ends := fun _ _ _ => False) lo rt.toLiveRt prog tbl hp c off hrel t
    ms1 hpc running hc csok sep hctx hlo hhi chain curIn inm enter
  refine ⟨fun out v edge => ?_, fun _ h => notLanding h.1, fun out final ended => ?_, ?_, ?_⟩
  · cases edge with
    | instruction _ step => exact absurd step (x86LTSR_stuck_extern lo.textLe off hpc)
    | reduction hcost _ =>
      change obj.redsSites t.pc = _ at hcost
      rw [noSite] at hcost
      cases hcost
    | gc h =>
      obtain ⟨rfl, ⟨hy, rfl⟩ | ⟨hr, rfl⟩ | ⟨hg, room, rfl⟩⟩ := h
      · exact live.1 _ _ (EventEdge.gc (I := x86LTSR obj.text obj.relocs dataAddr)
          (abi := liveAbi obj xr fun _ _ _ => False) (runtime := R) (reds := x86RedsBackend obj.text)
          (costs := obj.redsSites) (world := ms1.proc.world) (words := 0) (t := yieldRet t) ⟨hy, rfl, rfl⟩)
      · obtain rfl := x86CalleeSym_raise_inj c (atSym_callee lo hr hpc hrel)
        exact raise_return hp A running
      · obtain rfl := growCallee hg
        exact grow_return hp A running hc enter limit room
    | observable _ h => exact h.elim
    | «bif» hbif hstep hres =>
      rename_i call outcome
      change (match liveCall obj t with
        | some call => some call
        | none => directCall obj t) = some call at hbif
      cases hl : liveCall obj t with
      | some call' =>
        rw [hl] at hbif
        obtain rfl := Option.some.inj hbif
        obtain ⟨hlive, -⟩ := live_spec hl
        rcases hres with ⟨-, rfl⟩ | ⟨hb, -⟩
        · exact live.1 _ _ (EventEdge.bif (I := x86LTSR obj.text obj.relocs dataAddr)
            (abi := liveAbi obj xr fun _ _ _ => False) (runtime := R) (reds := x86RedsBackend obj.text)
            (costs := obj.redsSites) (world := ms1.proc.world) (t := popRet xr t outcome) (outcome := outcome)
            hl hstep rfl)
        · exact absurd (atSym_unique lo (atApply_sym hlive.1) hb) (by decide)
      | none =>
        rw [hl] at hbif
        obtain ⟨hd, rfl⟩ := direct_spec hbif
        have hcc := x86CalleeSym_bif_inj c (atSym_callee lo hd.1 hpc hrel)
        subst hcc
        obtain ⟨key, hm, hf, arg⟩ := hd.2.choose_spec
        rcases hres with ⟨ha, -⟩ | ⟨-, rfl⟩
        · exact absurd (atSym_unique lo (atApply_sym ha) hd.1) (by decide)
        · rw [bifStep_mono rt hm hf] at hstep
          simp only [Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl, rfl⟩ := hstep
          exact direct_return rt hp A running chain curIn key hm hf arg
  · exfalso
    cases ended with
    | exited h => exact notLanding h.1
    | returned h => exact notLanding h.1
  · by_cases hy : AtYield obj t
    · exact .inl ⟨_, _, .gc (words := 0) (t := yieldRet t) ⟨rfl, .inl ⟨hy, rfl⟩⟩⟩
    by_cases hr : AtSym obj raiseSym t
    · exact .inl ⟨_, _, .gc (words := 0) (t := raiseRet t) ⟨rfl, .inr (.inl ⟨hr, rfl⟩)⟩⟩
    by_cases hg : AtSym obj growSym t
    · by_cases room : GrowRoom t
      · exact .inl ⟨_, _, .gc (words := 0) (t := growRet t) ⟨rfl, .inr (.inr ⟨hg, room, rfl⟩)⟩⟩
      · exact .inr (.inr (.inr ⟨.stackExhausted, rfl, hg, room⟩))
    cases hl : liveCall obj t with
    | some call =>
      obtain ⟨hlive, -⟩ := live_spec hl
      exact .inl (ret_bifEdge ms1.proc.world (bifAt_live hl) fun out => ⟨popRet xr t out, .inl ⟨hlive.1, rfl⟩⟩)
    | none =>
      cases hd : directCall obj t with
      | some call =>
        obtain ⟨hdir, -⟩ := direct_spec hd
        exact .inl (ret_bifEdge ms1.proc.world (bifAt_direct hl hd) fun out => ⟨directRet t out, .inr ⟨hdir.1, rfl⟩⟩)
      | none => exact .inr (.inr (.inl ⟨⟨off, _, hpc, hrel⟩, hl, hd, hy, hr, hg⟩))
  · rintro ⟨-, hg, full⟩
    obtain rfl := growCallee hg
    exact ⟨rfl, grow_exit A running hc csok enter limit full⟩

/-! ## The marks -/

/-- Away from the thunk entries the model marks no runtime event and does not stop. -/
theorem ret_quiet_far {s : X86St} (far : ∀ off, s.pc ≠ externPc off) :
    (retAbi (World := World) obj xr).bifAt s = none ∧ (∀ words t, ¬ (retAbi (World := World) obj xr).gcAt s words t) ∧
      (∀ event world next t, ¬ (retAbi (World := World) obj xr).otherEvent s event world next t) ∧
      ¬ (retAbi (World := World) obj xr).failStopAt s := by
  have no : ∀ S, ¬ AtSym obj S s := fun _ ⟨off, h, _⟩ => far off h
  refine ⟨?_, ?_, fun _ _ _ _ h => h, fun h => ?_⟩
  · change (match liveCall obj s with
      | some call => some call
      | none => directCall obj s) = none
    cases hl : liveCall obj s with
    | some call => exact (no _ (atApply_sym (live_spec hl).choose.1)).elim
    | none =>
      cases hd : directCall obj s with
      | some call => exact (no _ (direct_spec hd).choose.1).elim
      | none => rfl
  · rintro _ _ ⟨-, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact no _ (atYield_sym h)
    · exact no _ h
    · exact no _ h
  · obtain ⟨⟨off, _, h, -⟩, -⟩ := h
    exact far off h

theorem ret_codeQuiet (lo : LiveObj obj xr) :
    CodeQuiet x86View (retAbi (World := World) obj xr) obj.text.length := by
  intro s lt
  change s.pc < _ at lt
  have below := lo.below
  have far : ∀ off, s.pc ≠ externPc off := by
    intro off h
    unfold externPc at h
    unfold bootRetNat at below
    omega
  have ne : s.pc ≠ bootRetNat := by omega
  obtain ⟨q1, q2, q3, q4⟩ := ret_quiet_far (World := World) (obj := obj) (xr := xr) far
  exact ⟨q1, q2, q3, fun _ h => ne h.1, fun _ h => ne h.1, q4⟩

/-- The landing, in a runtime that never holds a fetched exit. -/
theorem ret_landing (lo : LiveObj obj xr) (no : ∀ w, R.fetchedExit w = none) :
    ReturnLanding x86View (retAbi obj xr) R Arch.x86 abiReal noLiterals obj.text.length bootRetBV.toNat :=
  have f0 := returnLanding_ofF0 (abi := retAbi obj xr) (runtime := R) rfl rfl
    (fun _ hpc => ret_quiet_far (landing_far hpc))
    (fun _ w _ => ⟨fun h => (nomatch (show EnvEnd.killed = EnvEnd.stackExhausted from h.1)),
      fun h => by simp [no w] at h⟩)
  { outside := by rw [bootRetBV_toNat]; exact Nat.le_of_lt lo.below
    notThunk := f0.notThunk
    quiet := f0.quiet
    done := f0.done
    killed := f0.killed
    nonValue := f0.nonValue
    repr := f0.repr
    exitSound := f0.exitSound }

theorem ret_failStopScope : FailStopScope x86View (retAbi (World := World) obj xr) (RelocAtX86 obj.relocs) :=
  fun _ h => h.1

/-- The only end the environment marks is an exhausted reservation, at a relocated call to the grow thunk. -/
theorem ret_envEndScope : EnvEndScope x86View (retAbi obj xr) R (RelocAtX86 obj.relocs) bootRetBV.toNat := by
  rintro s w e ⟨rfl, ⟨off, hpc, hrel⟩, -⟩
  exact .inr ⟨off, hpc, hrel⟩

/-! ## The edges, for a chosen entry state -/

/-- `liveAbi`'s edges are `retAbi`'s. -/
theorem edge_lift {ends : X86St → World → EnvEnd → Prop}
    {s v : EventState (x86LTSR obj.text obj.relocs dataAddr).St World} {out : Trace}
    (h : EventEdge (x86LTSR obj.text obj.relocs dataAddr) (liveAbi obj xr ends) R (x86RedsBackend obj.text)
      obj.redsSites s out v) :
    EventEdge (x86LTSR obj.text obj.relocs dataAddr) (retAbi obj xr) R (x86RedsBackend obj.text)
      obj.redsSites s out v := by
  cases h with
  | instruction h1 h2 => exact EventEdge.instruction h1 h2
  | reduction h1 h2 => exact EventEdge.reduction h1 h2
  | @gc s t world words h =>
    obtain ⟨hy, hw, ht⟩ := h
    exact EventEdge.gc (I := x86LTSR obj.text obj.relocs dataAddr) (abi := retAbi obj xr) (s := s) (t := t)
      (words := words) ⟨hw, .inl ⟨hy, ht⟩⟩
  | observable _ h => exact h.elim
  | @«bif» s t world next call outcome trace h1 h2 h3 =>
    have h1' : liveCall obj s = some call := h1
    exact EventEdge.bif (I := x86LTSR obj.text obj.relocs dataAddr) (abi := retAbi obj xr) (s := s) (t := t)
      (outcome := outcome) (bifAt_live h1') h2 (.inl ⟨(live_spec h1').choose.1, h3⟩)

/-- Where `liveAbi` does not stop, `retAbi` does not. -/
theorem goes_lift {ends : X86St → World → EnvEnd → Prop} {s : X86St} (h : ¬ (liveAbi obj xr ends).failStopAt s) :
    ¬ (retAbi (World := World) obj xr).failStopAt s :=
  fun ⟨h1, h2, _, h4, _⟩ => h ⟨h1, h2, h4⟩

/-- At a `raise` entry the runtime returns. -/
theorem edge_of_raise (w : World) {s : X86St} (h : AtSym obj raiseSym s) :
    EventEdge (x86LTSR obj.text obj.relocs dataAddr) (retAbi obj xr) R (x86RedsBackend obj.text) obj.redsSites
        ⟨s, w⟩ [.evGcSafepoint 0] ⟨raiseRet s, w⟩ ∧
      ¬ (retAbi (World := World) obj xr).failStopAt s :=
  ⟨EventEdge.gc (I := x86LTSR obj.text obj.relocs dataAddr) (abi := retAbi obj xr) (runtime := R)
    (reds := x86RedsBackend obj.text) (costs := obj.redsSites) (world := w) (words := 0) (t := raiseRet s)
    ⟨rfl, .inr (.inl ⟨h, rfl⟩)⟩, fun hf => hf.2.2.2.2.1 h⟩

/-- At a grow entry with room the runtime returns. -/
theorem edge_of_grow (w : World) {s : X86St} (h : AtSym obj growSym s) (room : GrowRoom s) :
    EventEdge (x86LTSR obj.text obj.relocs dataAddr) (retAbi obj xr) R (x86RedsBackend obj.text) obj.redsSites
        ⟨s, w⟩ [.evGcSafepoint 0] ⟨growRet s, w⟩ ∧
      ¬ (retAbi (World := World) obj xr).failStopAt s :=
  ⟨EventEdge.gc (I := x86LTSR obj.text obj.relocs dataAddr) (abi := retAbi obj xr) (runtime := R)
    (reds := x86RedsBackend obj.text) (costs := obj.redsSites) (world := w) (words := 0) (t := growRet s)
    ⟨rfl, .inr (.inr ⟨h, room, rfl⟩)⟩, fun hf => hf.2.2.2.2.2 h⟩

/-- At a direct `monotonic_time/1` entry the runtime answers. -/
theorem edge_of_direct (lo : LiveObj obj xr) (rt : RetRt obj R) (w : World) {s : X86St} (hd : Direct obj s)
    {v : FullVal} (arg : FullRepr emptyView (s.r 2) v) :
    (∃ out, EventEdge (x86LTSR obj.text obj.relocs dataAddr) (retAbi obj xr) R (x86RedsBackend obj.text)
        obj.redsSites ⟨s, w⟩ out ⟨directRet s (monoOut v), w⟩) ∧
      ¬ (retAbi (World := World) obj xr).failStopAt s := by
  have hl : liveCall obj s = none := by
    cases h : liveCall obj s with
    | none => rfl
    | some call => exact absurd (atSym_unique lo (atApply_sym (live_spec h).choose.1) hd.1) (by decide)
  have hc : directCall obj s = some ⟨hd.2.choose.1, hd.2.choose.2.1, [hd.2.choose.2.2]⟩ := by
    unfold directCall; rw [dif_pos hd]
  obtain ⟨-, hm, hf, ha⟩ := hd.2.choose_spec
  have ev : v = hd.2.choose.2.2 := FullRepr.functional arg ha
  subst ev
  refine ⟨⟨_, EventEdge.bif (I := x86LTSR obj.text obj.relocs dataAddr) (abi := retAbi obj xr) (runtime := R)
    (reds := x86RedsBackend obj.text) (costs := obj.redsSites) (world := w)
    (bifAt_direct hl hc) (bifStep_mono rt hm hf w 0 _) (.inr ⟨hd.1, rfl⟩)⟩, fun h => ?_⟩
  have h3 : directCall obj s = none := h.2.2.1
  rw [hc] at h3
  cases h3

end BeamcProofs.Top.ThunkReturnAll

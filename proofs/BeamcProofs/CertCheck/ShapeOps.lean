import BeamcProofs.CertCheck.StructFacts
import BeamcProofs.Top.MachEvInst

/-!
# CUT-STRUCT-UNCHECKED: the cut-only reasons that read one op at a time (V1b)

What `cut_shape_why` (reasons 102 to 116 of `check_func_struct`) accepting says of each op of the
function: the StackMap rows of the calls that may collect (103), jumps to a bound label (106), callees in
range (107), supported ops (108), load sizes (109), the last op (111), the frame's size (113),
no jump table (116). The checks that read
several ops are elsewhere: the resolver's shape (105), the flags (110), the stack check (114).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.CertCheck.ShapeOps

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck BeamcProofs.Sim.F0.CertBridge
open MachEv MachRel
open BeamcCore.MachVerify
open Result ControlFlow
open BeamcProofs.CertCheck.StructFacts

/-! ## The scan loop -/

/-- A loop over `0 .. n` that ends with its flag: when it ends `true`, every index passed. -/
theorem scan {body : Usize × Bool → Result (ControlFlow (Usize × Bool) Bool)} {n : Nat}
    {Good : Nat → Prop}
    (hstep : ∀ k ok1 k' ok', body (k, ok1) = ok (cont (k', ok')) →
      k'.val = k.val + 1 ∧ (ok' = true → ok1 = true ∧ Good k.val))
    (hdone : ∀ k ok1 r, body (k, ok1) = ok (done r) → r = ok1 ∧ n ≤ k.val)
    (h : loop body (0#usize, true) = ok true) : ∀ q, q < n → Good q := by
  refine BeamcProofs.Opt.Escape.loop_success body
    (fun s : Usize × Bool => s.2 = true → ∀ q, q < s.1.val → Good q)
    (fun r => r = true → ∀ q, q < n → Good q) ?_ ?_ (0#usize, true) true
    (fun _ q hq => absurd hq (by simp)) h rfl
  · rintro ⟨k, ok1⟩ ⟨k', ok'⟩ hI hb ht q hq
    obtain ⟨hk, hg⟩ := hstep k ok1 k' ok' hb
    obtain ⟨h1, hgk⟩ := hg ht
    dsimp only at hq hI
    rw [hk] at hq
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with lt | e
    · exact hI h1 q lt
    · subst e; exact hgk
  · rintro ⟨k, ok1⟩ r hI hb ht q hq
    obtain ⟨rfl, hn⟩ := hdone k ok1 r hb
    exact hI ht q (by dsimp only; omega)

/-- The loop's flag update after a test. -/
theorem gate {b ok1 ok2 : Bool} (h : (if b = true then ok ok1 else ok false : Result Bool) = ok ok2) :
    ok2 = true → b = true ∧ ok1 = true := by
  cases b
  · intro ht; subst ht; simp at h
  · intro ht; subst ht; exact ⟨rfl, by simpa using h⟩

theorem slice_len_eq {α : Type} (xs : Slice α) : (Slice.len xs).val = xs.val.length := by
  rw [Slice.len_val]

/-- One test per element of a slice. -/
theorem scan_slice {α : Type} {xs : Slice α} {f : α → Result Bool}
    {body : Usize × Bool → Result (ControlFlow (Usize × Bool) Bool)}
    (hb : ∀ k ok1, body (k, ok1) =
      (if k < Slice.len xs then do
        let mo ← Slice.index_usize xs k
        let b ← f mo
        let ok2 ← if b = true then ok ok1 else ok false
        let k1 ← k + 1#usize
        ok (cont (k1, ok2))
      else ok (done ok1)))
    (h : loop body (0#usize, true) = ok true) :
    ∀ (q : Nat) (op : α), xs.val[q]? = some op → f op = ok true := by
  have key := scan (n := xs.val.length) (Good := fun q => ∀ op, xs.val[q]? = some op → f op = ok true)
    ?_ ?_ h
  · intro q op hop
    exact key q (List.getElem?_eq_some_iff.mp hop).1 op hop
  · intro k ok1 k' ok' hs
    rw [hb] at hs
    rcases ite_eq_iff.mp hs with ⟨_, hs⟩ | ⟨_, hs⟩
    swap
    · cases Result.ok_injective hs
    obtain ⟨mo, hmo, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨hk, hv⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo
    obtain ⟨b, hfb, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨ok2, ho, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨k1, hk1, hs⟩ := bind_ok_iff.mp hs
    cases Result.ok_injective hs
    refine ⟨add_one_ok hk1, fun ht => ?_⟩
    obtain ⟨rfl, h1⟩ := gate ho ht
    refine ⟨h1, fun op hop => ?_⟩
    rw [List.getElem?_eq_getElem hk] at hop
    rw [← Option.some.inj hop, ← hv]; exact hfb
  · intro k ok1 r hd
    rw [hb] at hd
    rcases ite_eq_iff.mp hd with ⟨_, hd⟩ | ⟨hge, hd⟩
    · exfalso
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      cases Result.ok_injective hd
    · cases Result.ok_injective hd
      refine ⟨rfl, ?_⟩
      have : ¬ k.val < (Slice.len xs).val := hge
      rw [slice_len_eq] at this
      omega

/-- One test per op of a function. -/
theorem scan_ops {ops : alloc.vec.Vec mach.MachOp} {f : mach.MachOp → Result Bool}
    {body : Usize × Bool → Result (ControlFlow (Usize × Bool) Bool)}
    (hb : ∀ k ok1, body (k, ok1) =
      (if k < Slice.len (alloc.vec.Vec.deref ops) then do
        let mo ← Slice.index_usize (alloc.vec.Vec.deref ops) k
        let b ← f mo
        let ok2 ← if b = true then ok ok1 else ok false
        let k1 ← k + 1#usize
        ok (cont (k1, ok2))
      else ok (done ok1)))
    (h : loop body (0#usize, true) = ok true) {q : Nat} {op : mach.MachOp}
    (hop : ops.val[q]? = some op) : f op = ok true :=
  scan_slice hb h q op (by rw [BeamcProofs.Ssa.deref_val]; exact hop)

/-! ## `cut_shape_why`: all of 102 to 116 -/

/-- The cut-only checks of `check_func_struct` on its record. -/
structure ShapeAcc (target : Target) (nfuncs : Usize) (x : RFx) : Prop where
  /-- 102 -/
  frames : BeamcCore.CertCheck.mach_verify.cert.call_frames_ok target x = ok true
  /-- 103 -/
  rows : BeamcCore.CertCheck.mach_verify.cert.call_rows_ok x.mf = ok true
  /-- 105 -/
  ind : BeamcCore.CertCheck.mach_verify.cert.ind_jumps_ok x = ok true
  /-- 106 -/
  jumps : BeamcCore.CertCheck.mach_verify.cert.jumps_bound (alloc.vec.Vec.deref x.mf.ops)
    (alloc.vec.Vec.deref x.label_at) = ok true
  /-- 107 -/
  callees : BeamcCore.CertCheck.mach_verify.cert.callees_ok (alloc.vec.Vec.deref x.mf.ops) nfuncs = ok true
  /-- 108 -/
  supported : BeamcCore.CertCheck.mach_verify.cert.ops_supported (alloc.vec.Vec.deref x.mf.ops) = ok true
  /-- 109 -/
  sizes : BeamcCore.CertCheck.mach_verify.cert.load_sizes_ok (alloc.vec.Vec.deref x.mf.ops) = ok true
  /-- 110 -/
  flags : BeamcCore.CertCheck.mach_verify.cert.flags_defined (alloc.vec.Vec.deref x.mf.ops)
    (alloc.vec.Vec.deref x.label_at) x.a.lr = ok true
  /-- 111 -/
  ends : BeamcCore.CertCheck.mach_verify.cert.ends_ok (alloc.vec.Vec.deref x.mf.ops) = ok true
  /-- 112 -/
  spStores : BeamcCore.CertCheck.mach_verify.cert.sp_stores_ok x = ok true
  /-- 113 -/
  window : x.frame.val ≤ 18552
  /-- 114 -/
  probe : BeamcCore.CertCheck.mach_verify.cert.stack_checked x = ok true
  /-- 115 -/
  regRoots : BeamcCore.CertCheck.mach_verify.cert.reg_roots_saved x.mf = ok true
  /-- 116 -/
  tables : alloc.vec.Vec.is_empty x.mf.jump_tables = ok true

/-- A test whose failure answers a nonzero code passed. -/
theorem why_step {x : Result Bool} {k : Result U16} {c : U16}
    (h : (do let b ← x; if b = true then k else ok c) = ok 0#u16) (hc : c.val ≠ 0) :
    x = ok true ∧ k = ok 0#u16 := by
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  cases b
  · exact absurd (congrArg UScalar.val (Result.ok_injective h)) hc
  · exact ⟨hb, h⟩

theorem shapeAcc_of_why {target : Target} {nfuncs : Usize} {x : RFx}
    (h : BeamcCore.CertCheck.mach_verify.cert.cut_shape_why target nfuncs x = ok 0#u16) :
    ShapeAcc target nfuncs x := by
  unfold BeamcCore.CertCheck.mach_verify.cert.cut_shape_why at h
  dsimp only at h
  obtain ⟨h102, h⟩ := why_step h (by decide)
  obtain ⟨h103, h⟩ := why_step h (by decide)
  obtain ⟨h105, h⟩ := why_step h (by decide)
  obtain ⟨h106, h⟩ := why_step h (by decide)
  obtain ⟨h107, h⟩ := why_step h (by decide)
  obtain ⟨h108, h⟩ := why_step h (by decide)
  obtain ⟨h109, h⟩ := why_step h (by decide)
  obtain ⟨h110, h⟩ := why_step h (by decide)
  obtain ⟨h111, h⟩ := why_step h (by decide)
  obtain ⟨h112, h⟩ := why_step h (by decide)
  obtain ⟨i, hi, h⟩ := bind_ok_iff.mp h
  have hiv : i.val = 18552 := by
    have := (uadd_val hi).1
    rw [this]
    unfold BeamcCore.CertCheck.mach_verify.cert.STACK_GUARD
    rfl
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨hw, h⟩
  · exact absurd (congrArg UScalar.val (Result.ok_injective h)) (by decide)
  obtain ⟨h114, h⟩ := why_step h (by decide)
  obtain ⟨h115, h⟩ := why_step h (by decide)
  obtain ⟨h116, -⟩ := why_step h (by decide)
  refine ⟨h102, h103, h105, h106, h107, h108, h109, h110, h111, h112, ?_, h114, h115, h116⟩
  have : ¬ i.val < x.frame.val := hw
  omega

/-! ## 116 -/

/-- 116: no jump table. -/
theorem ShapeAcc.no_tables {target : Target} {nfuncs : Usize} {x : RFx} (a : ShapeAcc target nfuncs x) :
    x.mf.jump_tables.val = [] := by
  have h := a.tables
  simp [alloc.vec.Vec.is_empty] at h
  exact List.eq_nil_of_length_eq_zero (by simpa using h)

/-! ## 107, 108, 109, 111 -/

/-- The ops 108 refuses for their arithmetic. -/
def ArithOp : mach.MachOp → Prop
  | .DivRem _ | .FloatBin _ _ _ _ | .FloatSqrt _ _ | .FloatNeg _ _ | .FloatToInt _ _ => True
  | _ => False

/-- 108: no division and no float arithmetic. -/
theorem ShapeAcc.no_arith {target : Target} {nfuncs : Usize} {x : RFx}
    (a : ShapeAcc target nfuncs x) {k : Nat} {op : mach.MachOp} (hk : x.mf.ops.val[k]? = some op) :
    ¬ ArithOp op := by
  have h := scan_ops (f := BeamcCore.CertCheck.mach_verify.cert.op_supported) (fun _ _ => rfl)
    a.supported hk
  intro hu
  cases op <;> first
    | exact hu
    | (unfold BeamcCore.CertCheck.mach_verify.cert.op_supported at h; simp at h)

/-- 108: no wait for a message (`RecvWait` may resume at its own call). -/
theorem ShapeAcc.no_wait {target : Target} {nfuncs : Usize} {x : RFx}
    (a : ShapeAcc target nfuncs x) {k : Nat} {sp : U32} :
    x.mf.ops.val[k]? ≠ some (.CallRt .RecvWait sp) := by
  intro hk
  have h := scan_ops (f := BeamcCore.CertCheck.mach_verify.cert.op_supported) (fun _ _ => rfl)
    a.supported hk
  unfold BeamcCore.CertCheck.mach_verify.cert.op_supported at h
  simp at h

/-- `label_bound`: the label is in the table, with a position. -/
theorem label_bound_ok {v : alloc.vec.Vec U32} {l : U32}
    (h : BeamcCore.CertCheck.mach_verify.cert.label_bound (alloc.vec.Vec.deref v) l = ok true) :
    ∃ p, (v.val.map (·.val))[l.val]? = some p ∧ p ≠ NONE := by
  unfold BeamcCore.CertCheck.mach_verify.cert.label_bound at h
  simp only [lift, bind_ok] at h
  have hc : (UScalar.cast .Usize l).val = l.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
  · simp at h
  obtain ⟨i3, hi3, h⟩ := bind_ok_iff.mp h
  obtain ⟨hlt, hv⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hi3
  have hat : (alloc.vec.Vec.deref v).val[(UScalar.cast .Usize l).val]? = some i3 := by
    rw [List.getElem?_eq_getElem hlt, ← hv]
  rw [BeamcProofs.Ssa.deref_val, hc] at hat
  refine ⟨i3.val, by rw [List.getElem?_map, hat]; rfl, fun e => ?_⟩
  have e' : i3 = BeamcCore.CertCheck.mach_verify.cert.NONE := by
    apply UScalar.eq_of_val_eq
    unfold BeamcCore.CertCheck.mach_verify.cert.NONE core.num.U32.MAX
    rw [e]; rfl
  rw [e'] at h
  simp at h

/-- 106: a jump goes to a label the function binds. -/
theorem ShapeAcc.jump_label {target : Target} {nfuncs : Usize} {x : RFx}
    (a : ShapeAcc target nfuncs x) (hl : LabelsOf x.mf.ops.val (x.label_at.val.map (·.val)))
    {k : Nat} {l : U32}
    (hk : x.mf.ops.val[k]? = some (.Jmp l) ∨ ∃ c, x.mf.ops.val[k]? = some (.Jcc c l)) :
    ∃ j : Nat, x.mf.ops.val[j]? = some (.Label l) := by
  have h : BeamcCore.CertCheck.mach_verify.cert.label_bound (alloc.vec.Vec.deref x.label_at) l = ok true := by
    rcases hk with hk | ⟨c, hk⟩
    · exact scan_ops
        (f := fun mo => BeamcCore.CertCheck.mach_verify.cert.jump_bound mo (alloc.vec.Vec.deref x.label_at))
        (fun _ _ => rfl) a.jumps hk
    · exact scan_ops
        (f := fun mo => BeamcCore.CertCheck.mach_verify.cert.jump_bound mo (alloc.vec.Vec.deref x.label_at))
        (fun _ _ => rfl) a.jumps hk
  obtain ⟨p, hp, hne⟩ := label_bound_ok h
  have hpos : labelPos (x.label_at.val.map (·.val)) l.val = p := by
    unfold labelPos; rw [hp]; rfl
  obtain ⟨l', hv, hat⟩ := hl.sound l.val p hpos hne
  obtain rfl : l' = l := UScalar.eq_of_val_eq hv
  exact ⟨p, hat⟩

/-- 109: an indexed load reads 1, 2, 4 or 8 bytes. -/
theorem ShapeAcc.load_size {target : Target} {nfuncs : Usize} {x : RFx}
    (a : ShapeAcc target nfuncs x) {k : Nat} {d b i sz : U8}
    (hk : x.mf.ops.val[k]? = some (.LoadIdx d b i sz)) : LoadIdxSize sz := by
  have h := scan_ops
    (f := BeamcCore.CertCheck.mach_verify.cert.load_size_ok) (fun _ _ => rfl) a.sizes hk
  unfold BeamcCore.CertCheck.mach_verify.cert.load_size_ok at h
  dsimp only at h
  unfold LoadIdxSize
  rcases ite_eq_iff.mp h with ⟨e, _⟩ | ⟨_, h⟩
  · exact .inl (by rw [e]; rfl)
  rcases ite_eq_iff.mp h with ⟨e, _⟩ | ⟨_, h⟩
  · exact .inr (.inl (by rw [e]; rfl))
  rcases ite_eq_iff.mp h with ⟨e, _⟩ | ⟨_, h⟩
  · exact .inr (.inr (.inl (by rw [e]; rfl)))
  · have e : sz = 8#u8 := by simpa using Result.ok_injective h
    exact .inr (.inr (.inr (by rw [e]; rfl)))

/-- 111: the last op ends the function's code. -/
def EndOp : mach.MachOp → Prop
  | .Ret | .Trap | .Jmp _ | .TailJmpFunc _ | .TailJmpInd _ => True
  | _ => False

theorem ShapeAcc.last {target : Target} {nfuncs : Usize} {x : RFx} (a : ShapeAcc target nfuncs x) :
    0 < x.mf.ops.val.length ∧
      ∃ op, x.mf.ops.val[x.mf.ops.val.length - 1]? = some op ∧ EndOp op := by
  have h := a.ends
  unfold BeamcCore.CertCheck.mach_verify.cert.ends_ok at h
  dsimp only at h
  have hl : (Slice.len (alloc.vec.Vec.deref x.mf.ops)).val = x.mf.ops.val.length := by
    rw [slice_len_eq, BeamcProofs.Ssa.deref_val]
  rcases ite_eq_iff.mp h with ⟨_, h⟩ | ⟨hn, h⟩
  · simp at h
  have hpos : 0 < x.mf.ops.val.length := by
    rcases Nat.eq_zero_or_pos x.mf.ops.val.length with e | e
    · exact absurd (UScalar.eq_of_val_eq (by rw [hl, e]; rfl)) hn
    · exact e
  obtain ⟨i, hi, h⟩ := bind_ok_iff.mp h
  have hiv : i.val = x.mf.ops.val.length - 1 := by
    have := UScalar.sub_equiv (Slice.len (alloc.vec.Vec.deref x.mf.ops)) 1#usize
    rw [hi] at this
    simp at this
    omega
  obtain ⟨mo, hmo, h⟩ := bind_ok_iff.mp h
  obtain ⟨hlt, hv⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hmo
  have hat : (alloc.vec.Vec.deref x.mf.ops).val[i.val]? = some mo := by
    rw [List.getElem?_eq_getElem hlt, ← hv]
  rw [BeamcProofs.Ssa.deref_val, hiv] at hat
  refine ⟨hpos, mo, hat, ?_⟩
  · cases mo <;> first | trivial | (cases Result.ok_injective h)

/-- Control does not run off the end: an op that does not end the code has a successor. -/
theorem ShapeAcc.inside {target : Target} {nfuncs : Usize} {x : RFx} (a : ShapeAcc target nfuncs x)
    {k : Nat} {op : mach.MachOp} (hk : x.mf.ops.val[k]? = some op) (hne : ¬ EndOp op) :
    k + 1 < x.mf.ops.val.length := by
  obtain ⟨_, op', hl, he⟩ := a.last
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  rcases Nat.lt_or_ge (k + 1) x.mf.ops.val.length with h | h
  · exact h
  · have e : k = x.mf.ops.val.length - 1 := by omega
    rw [← e, hk] at hl
    exact absurd (Option.some.inj hl ▸ he) hne

/-! ### 107 -/

/-- The id of native thunk `t`, whose discriminant is `d`: `4294967271 + d = r`. -/
local macro "thunk_id" t:term:max d:term:max r:term:max : tactic => `(tactic| (
  have c25 : ∀ p, (UScalar.cast .U32 (Usize.ofNatCore 25 p) : U32) = 25#u32 := fun p => by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp [Usize.ofNatCore] <;> decide)]
    first | rfl | simp [Usize.ofNatCore]
  have s1 : (25#u32 - 1#u32 : Result U32) = .ok 24#u32 := rfl
  have s2 : (core.num.U32.MAX - 24#u32 : Result U32) = .ok 4294967271#u32 := by
    first | rfl | (unfold core.num.U32.MAX; rfl) | decide
  have dv : (IScalar.hcast .U32
      (BeamcCore.Mach.abi_names.native_thunk.NativeThunk.read_discriminant $t) : U32) = $d := by
    apply UScalar.eq_of_val_eq
    rw [IScalar.hcast_val_eq]
    first
      | rfl
      | simp [BeamcCore.Mach.abi_names.native_thunk.NativeThunk.read_discriminant]
      | (simp [BeamcCore.Mach.abi_names.native_thunk.NativeThunk.read_discriminant]; rfl)
  have s3 : (4294967271#u32 + $d : Result U32) = .ok $r := rfl
  unfold BeamcCore.CertCheck.abi_names.native_thunk.NativeThunk.func_id
    BeamcCore.CertCheck.abi_names.native_thunk.NativeThunk.FIRST_FUNC_ID
    BeamcCore.CertCheck.abi_names.native_thunk.NativeThunk.ALL
  simp [lift, read_discriminant, Array.to_slice, Slice.len]
  simp only [c25, s1, bind_ok, s2, dv, s3]))

theorem id_bifDirect : BeamcCore.CertCheck.abi_names.native_thunk.NativeThunk.func_id .CallBifDirect =
    ok 4294967291#u32 := by
  thunk_id (BeamcCore.Mach.abi_names.native_thunk.NativeThunk.CallBifDirect) (20#u32) (4294967291#u32)
theorem id_applyMfaPacked : BeamcCore.CertCheck.abi_names.native_thunk.NativeThunk.func_id .ApplyMfaPacked =
    ok 4294967292#u32 := by
  thunk_id (BeamcCore.Mach.abi_names.native_thunk.NativeThunk.ApplyMfaPacked) (21#u32) (4294967292#u32)
theorem id_recvNext : BeamcCore.CertCheck.abi_names.native_thunk.NativeThunk.func_id .RecvNext =
    ok 4294967293#u32 := by
  thunk_id (BeamcCore.Mach.abi_names.native_thunk.NativeThunk.RecvNext) (22#u32) (4294967293#u32)
theorem id_flatMapPut1 : BeamcCore.CertCheck.abi_names.native_thunk.NativeThunk.func_id .FlatMapPut1 =
    ok 4294967294#u32 := by
  thunk_id (BeamcCore.Mach.abi_names.native_thunk.NativeThunk.FlatMapPut1) (23#u32) (4294967294#u32)
theorem id_flatMapGet1 : BeamcCore.CertCheck.abi_names.native_thunk.NativeThunk.func_id .FlatMapGet1 =
    ok 4294967295#u32 := by
  thunk_id (BeamcCore.Mach.abi_names.native_thunk.NativeThunk.FlatMapGet1) (24#u32) (4294967295#u32)

/-- `is_call_thunk` is the model's `reservedThunk`. -/
theorem is_call_thunk_ok {f : U32} {b : Bool}
    (h : BeamcCore.CertCheck.mach_verify.cert.is_call_thunk f = ok b) :
    b = (BeamcProofs.Top.reservedThunk f.val).isSome := by
  unfold BeamcCore.CertCheck.mach_verify.cert.is_call_thunk at h
  rw [id_bifDirect, id_applyMfaPacked, id_recvNext, id_flatMapPut1, id_flatMapGet1] at h
  simp only [bind_ok] at h
  unfold BeamcProofs.Top.reservedThunk
  have e : ∀ c : U32, f = c ↔ f.val = c.val := fun c => ⟨congrArg _, UScalar.eq_of_val_eq⟩
  simp only [e] at h
  norm_num at h ⊢
  split_ifs at h ⊢ <;> simp_all

/-- 107: a `CallFunc` names a function of the program or one of the call thunks. -/
theorem ShapeAcc.callFunc {target : Target} {nfuncs : Usize} {x : RFx} (a : ShapeAcc target nfuncs x)
    {k : Nat} {f sp : U32} (hk : x.mf.ops.val[k]? = some (.CallFunc f sp)) :
    f.val < nfuncs.val ∨ (BeamcProofs.Top.reservedThunk f.val).isSome := by
  have h := scan_ops
    (f := fun mo => BeamcCore.CertCheck.mach_verify.cert.callee_ok mo nfuncs) (fun _ _ => rfl)
    a.callees hk
  unfold BeamcCore.CertCheck.mach_verify.cert.callee_ok at h
  simp only [lift, bind_ok] at h
  have hc : (UScalar.cast .Usize f).val = f.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  rcases ite_eq_iff.mp h with ⟨hlt, _⟩ | ⟨_, h⟩
  · left; have : (UScalar.cast .Usize f).val < nfuncs.val := hlt
    omega
  · right; exact (is_call_thunk_ok h).symm

/-- 107: a `TailJmpFunc` names a function of the program. -/
theorem ShapeAcc.tailFunc {target : Target} {nfuncs : Usize} {x : RFx} (a : ShapeAcc target nfuncs x)
    {k : Nat} {f : U32} (hk : x.mf.ops.val[k]? = some (.TailJmpFunc f)) : f.val < nfuncs.val := by
  have h := scan_ops
    (f := fun mo => BeamcCore.CertCheck.mach_verify.cert.callee_ok mo nfuncs) (fun _ _ => rfl)
    a.callees hk
  unfold BeamcCore.CertCheck.mach_verify.cert.callee_ok at h
  simp only [lift, bind_ok] at h
  have hc : (UScalar.cast .Usize f).val = f.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hlt : UScalar.cast .Usize f < nfuncs := by simpa using Result.ok_injective h
  have : (UScalar.cast .Usize f).val < nfuncs.val := hlt
  omega

/-! ## 103 -/

/-- 103: a call that may collect names a safepoint, one of the function's StackMap rows. -/
def RowNamed (rows : Nat) (sp : U32) : Prop := sp.val ≠ 2 ^ 32 - 1 ∧ sp.val < rows

theorem ShapeAcc.callRow {target : Target} {nfuncs : Usize} {x : RFx} (a : ShapeAcc target nfuncs x)
    {k : Nat} {op : mach.MachOp} {sp : U32} (hk : x.mf.ops.val[k]? = some op)
    (hs : BeamcCore.CertCheck.mach_verify.cert.collecting_safepoint op = ok (some sp)) :
    RowNamed x.mf.safepoints.val.length sp := by
  have hl : (alloc.vec.Vec.len x.mf.safepoints).val = x.mf.safepoints.val.length := by
    simp [alloc.vec.Vec.len]
  have hall := scan (n := x.mf.ops.val.length)
    (Good := fun q => ∀ op, x.mf.ops.val[q]? = some op →
      BeamcCore.CertCheck.mach_verify.cert.call_row_ok op (alloc.vec.Vec.len x.mf.safepoints) = ok true)
    ?_ ?_ a.rows
  · have h := hall k (List.getElem?_eq_some_iff.mp hk).1 op hk
    unfold BeamcCore.CertCheck.mach_verify.cert.call_row_ok at h
    rw [hs, bind_ok] at h
    dsimp only at h
    rcases ite_eq_iff.mp h with ⟨hne, h⟩ | ⟨_, h⟩
    swap
    · simp at h
    simp only [lift, bind_ok] at h
    have hc : (UScalar.cast .Usize sp).val = sp.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have hlt : UScalar.cast .Usize sp < alloc.vec.Vec.len x.mf.safepoints := by
      simpa using Result.ok_injective h
    have hlt' : (UScalar.cast .Usize sp).val < (alloc.vec.Vec.len x.mf.safepoints).val := hlt
    refine ⟨fun e => ?_, by omega⟩
    have : sp = BeamcCore.CertCheck.mach.NO_SAFEPOINT := by
      apply UScalar.eq_of_val_eq
      unfold BeamcCore.CertCheck.mach.NO_SAFEPOINT core.num.U32.MAX
      rw [e]; rfl
    rw [this] at hne
    simp at hne
  · intro q ok1 q' ok' hs
    replace hs : BeamcCore.CertCheck.mach_verify.cert.call_rows_ok_loop.body x.mf q ok1 =
      ok (cont (q', ok')) := hs
    unfold BeamcCore.CertCheck.mach_verify.cert.call_rows_ok_loop.body at hs
    dsimp only at hs
    rcases ite_eq_iff.mp hs with ⟨_, hs⟩ | ⟨_, hs⟩
    swap
    · cases Result.ok_injective hs
    obtain ⟨mo, hmo, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨hq, hv⟩ := vec_index_ok hmo
    obtain ⟨b, hfb, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨ok2, ho, hs⟩ := bind_ok_iff.mp hs
    obtain ⟨k1, hk1, hs⟩ := bind_ok_iff.mp hs
    cases Result.ok_injective hs
    refine ⟨add_one_ok hk1, fun ht => ?_⟩
    obtain ⟨rfl, h1⟩ := gate ho ht
    refine ⟨h1, fun op hop => ?_⟩
    rw [List.getElem?_eq_getElem hq] at hop
    rw [← Option.some.inj hop, ← hv]; exact hfb
  · intro q ok1 r hd
    replace hd : BeamcCore.CertCheck.mach_verify.cert.call_rows_ok_loop.body x.mf q ok1 = ok (done r) := hd
    unfold BeamcCore.CertCheck.mach_verify.cert.call_rows_ok_loop.body at hd
    dsimp only at hd
    rcases ite_eq_iff.mp hd with ⟨_, hd⟩ | ⟨hge, hd⟩
    · exfalso
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      obtain ⟨_, _, hd⟩ := bind_ok_iff.mp hd
      cases Result.ok_injective hd
    · cases Result.ok_injective hd
      exact ⟨rfl, by simpa [alloc.vec.Vec.len] using hge⟩

end BeamcProofs.CertCheck.ShapeOps

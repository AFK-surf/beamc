import BeamcProofs.CertCheck.BifVals
import BeamcProofs.CertCheck.CaughtPos
import BeamcProofs.RouteB.Checker.CutUnwindEntry

/-!
# The source at an `Add` / `Sub` row (ARITH-CALL-RUN; LV)

* `next_common`: runs from one state form a chain (`resumeStep` is a function), so a family of states each reached by a
  silent run has a first one, and a silent run leads from it to every other. The accepted paths of one arithmetic call
  can pair it with different rows (`CutInv.Lag`); this is the state they have in common after it.
* `arith_ins`: the row paired with `B_ADD` / `B_SUB` is an `Add` / `Sub` of terms, without an overflow exit.
* `step_arith`: its step is OTP's mixed arithmetic on the operands' values, silent, or a raise.

The consumer is `ArithPair`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.ArithStep

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarrierRow (IsArith)
open BeamcProofs.CertCheck.CaughtPos (CaughtPos IsCheck quiet_no_land via_some)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.RouteB.Checker.CutUnwindEntry (NoHandlers unwind_noHandler)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym (hasType_iff NONE InstrSym)
open BeamcProofs.SsaSym.Ext
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot blockPc)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Spec FullMachine FullSsa

variable {World : Type}

/-! ## The first of the states silent runs reach -/

/-- `ResVia`, its steps counted. -/
inductive ResN (P : State World → Prop) (runtime : Runtime World) (code : Program) :
    Nat → State World → Trace → State World → Prop
  | refl (s : State World) : ResN P runtime code 0 s [] s
  | step {n : Nat} {s s' s'' : State World} {e es : Trace} : P s →
      BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next e s' →
      ResN P runtime code n s' es s'' → ResN P runtime code (n + 1) s (e ++ es) s''

theorem ResN.of_via {P : State World → Prop} {runtime : Runtime World} {code : Program} {s s' : State World}
    {tr : Trace} (h : ResVia P runtime code s tr s') : ∃ n, ResN P runtime code n s tr s' := by
  induction h with
  | refl s => exact ⟨0, .refl s⟩
  | step q h1 _ ih =>
    obtain ⟨n, ih⟩ := ih
    exact ⟨n + 1, .step q h1 ih⟩

theorem ResN.via {P : State World → Prop} {runtime : Runtime World} {code : Program} {n : Nat} {s s' : State World}
    {tr : Trace} (h : ResN P runtime code n s tr s') : ResVia P runtime code s tr s' := by
  induction h with
  | refl s => exact .refl s
  | step q h1 _ ih => exact .step q h1 ih

/-- The longer of two runs from one state goes through the end of the shorter. -/
theorem ResN.through {P : State World → Prop} {runtime : Runtime World} {code : Program} {n : Nat}
    {s s1 : State World} {tr1 : Trace} (h1 : ResN P runtime code n s tr1 s1) :
    ∀ {m : Nat} {s2 : State World} {tr2 : Trace}, ResN P runtime code m s tr2 s2 → n ≤ m →
      ∃ tr, ResVia P runtime code s1 tr s2 ∧ tr2 = tr1 ++ tr := by
  induction h1 with
  | refl s => exact fun h2 _ => ⟨_, h2.via, rfl⟩
  | step _ hs _ ih =>
    intro m s2 tr2 h2 le
    cases h2 with
    | refl => omega
    | step _ hs' r =>
      rw [hs] at hs'
      cases hs'
      obtain ⟨tr, h, e⟩ := ih r (by omega)
      exact ⟨tr, h, by rw [e, List.append_assoc]⟩

/-- **The state the runs have in common**: of the states `G`, each a silent run from `s`, one is first, and a silent run
leads from it to each of them. -/
theorem next_common {P : State World → Prop} {runtime : Runtime World} {code : Program} {s : State World}
    (nh : s.frame.handlers = []) (nc : s.frame.caught = none) {G : State World → Prop}
    (hG : ∀ σ, G σ → ∃ tr, ResVia P runtime code s tr σ ∧ eraseInternalEvents tr = [] ∧ ProcKeep s σ)
    (ne : ∃ σ, G σ) :
    ∃ σ, G σ ∧ ∀ σ', G σ' → ∃ tr, ResVia P runtime code σ tr σ' ∧ eraseInternalEvents tr = [] ∧ ProcKeep σ σ' := by
  classical
  have ex : ∃ n σ tr, G σ ∧ ResN P runtime code n s tr σ := by
    obtain ⟨σ, g⟩ := ne
    obtain ⟨tr, r, -⟩ := hG σ g
    obtain ⟨n, h⟩ := ResN.of_via r
    exact ⟨n, σ, tr, g, h⟩
  obtain ⟨σ, tr, g, r⟩ := Nat.find_spec ex
  refine ⟨σ, g, fun σ' g' => ?_⟩
  obtain ⟨tr', r', er', pk'⟩ := hG σ' g'
  obtain ⟨-, -, -, pk⟩ := hG σ g
  obtain ⟨m, h'⟩ := ResN.of_via r'
  obtain ⟨tr2, h2, rfl⟩ := r.through h' (Nat.find_min' ex ⟨σ', tr', g', h'⟩)
  rw [eraseInternalEvents_append] at er'
  exact ⟨tr2, h2, (List.append_eq_nil_iff.mp er').2, pk'.world.trans pk.world.symm, pk'.mailbox.trans pk.mailbox.symm,
    pk'.pid.trans pk.pid.symm, pk'.stack.trans pk.stack.symm, fun _ => pk'.handlers nh,
    fun x h => absurd (pk'.caught x h) (by rw [nc]; nofun)⟩

/-! ## The row -/

/-- All paired barriers of term arithmetic: `B_ADD`, `B_SUB`, `B_MUL`. -/
def IsAnyArith (op : Std.U32) : Prop := IsArith op ∨ op = mach_verify.segprod.B_MUL

instance (op : Std.U32) : Decidable (IsAnyArith op) := by unfold IsAnyArith; infer_instance

/-- The operation of an arithmetic barrier. -/
def arithOp (op : Std.U32) : I64Op :=
  if op = mach_verify.segprod.B_ADD then .add else if op = mach_verify.segprod.B_SUB then .sub else .mul

/-- The row of a term operation with no overflow exit. -/
def arithIns (op : I64Op) (d l r : BeamcCore.Opt.ssa.ValId) : BeamcCore.Opt.ssa.SsaInstr :=
  match op with
  | .add => .Add d l r none
  | .sub => .Sub d l r none
  | .mul => .Mul d l r none

/-- What the operation gives on two values. -/
abbrev arithRes (op : I64Op) (a b : FullVal) : Except Exception FullVal :=
  arithClass (mixedArithmetic op.floatOp op.eval a b)

theorem arithIns_dests (op : I64Op) (d l r : BeamcCore.Opt.ssa.ValId) :
    BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations (arithIns op d l r) = [d] := by
  cases op <;> rfl

/-- The barriers of the calls and of the other primitives are not arithmetic. -/
theorem key_notArith : ¬ IsArith certcheck_mach.path_check.B_CALL_DIRECT ∧
    ¬ IsArith certcheck_mach.path_check.B_CALL_BIF ∧ ¬ IsArith certcheck_mach.path_check.B_CALL_APPLY ∧
    ¬ IsArith certcheck_mach.path_check.B_SEND ∧ ¬ IsArith certcheck_mach.path_check.B_CALL_FUN ∧
    ¬ IsArith certcheck_mach.path_check.B_PRIM ∧ ¬ IsArith certcheck_mach.path_check.B_MAKE_FUN ∧
    ¬ IsArith certcheck_mach.path_check.B_TAIL_APPLY := by
  unfold certcheck_mach.path_check.B_CALL_DIRECT certcheck_mach.path_check.B_CALL_BIF
    certcheck_mach.path_check.B_CALL_APPLY certcheck_mach.path_check.B_SEND certcheck_mach.path_check.B_CALL_FUN
    certcheck_mach.path_check.B_PRIM certcheck_mach.path_check.B_MAKE_FUN certcheck_mach.path_check.B_TAIL_APPLY
    IsArith mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB
  decide

/-- The barriers of the calls and of the other primitives are not any arithmetic barrier (incl. `B_MUL`). -/
theorem key_notAnyArith : ¬ IsAnyArith certcheck_mach.path_check.B_CALL_DIRECT ∧
    ¬ IsAnyArith certcheck_mach.path_check.B_CALL_BIF ∧ ¬ IsAnyArith certcheck_mach.path_check.B_CALL_APPLY ∧
    ¬ IsAnyArith certcheck_mach.path_check.B_SEND ∧ ¬ IsAnyArith certcheck_mach.path_check.B_CALL_FUN ∧
    ¬ IsAnyArith certcheck_mach.path_check.B_PRIM ∧ ¬ IsAnyArith certcheck_mach.path_check.B_MAKE_FUN ∧
    ¬ IsAnyArith certcheck_mach.path_check.B_TAIL_APPLY := by
  unfold certcheck_mach.path_check.B_CALL_DIRECT certcheck_mach.path_check.B_CALL_BIF
    certcheck_mach.path_check.B_CALL_APPLY certcheck_mach.path_check.B_SEND certcheck_mach.path_check.B_CALL_FUN
    certcheck_mach.path_check.B_PRIM certcheck_mach.path_check.B_MAKE_FUN certcheck_mach.path_check.B_TAIL_APPLY
    IsAnyArith IsArith mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL
  decide

theorem two_vals_val {a b : BeamcCore.Opt.ssa.ValId} {v : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.two_vals a b = ok v) : v.val = [a, b] := by
  unfold certcheck_mach.path_check.two_vals at h
  obtain ⟨o, h1, h2⟩ := (bind_eq_ok _ _ _).mp h
  have e1 := BeamcProofs.CertCheck.SubstMemo.vec_push_ok h1
  have e2 := BeamcProofs.CertCheck.SubstMemo.vec_push_ok h2
  simp [e2, e1]

set_option maxHeartbeats 1000000 in
/-- **A row with an arithmetic barrier's key is an `Add`, `Sub`, or `Mul`** of the key's operands. -/
theorem key_arithRow_any {ins : BeamcCore.Opt.ssa.SsaInstr}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.barrier_key ins = ok (some key)) (ia : IsAnyArith key.1) :
    ∃ d l r o, key.2.2.val = [l, r] ∧
      ((ins = .Add d l r o ∧ arithOp key.1 = .add) ∨
        (ins = .Sub d l r o ∧ arithOp key.1 = .sub) ∨
        (ins = .Mul d l r o ∧ arithOp key.1 = .mul)) := by
  unfold certcheck_mach.path_check.barrier_key at h
  cases ins
  case Add d l r o =>
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    exact ⟨d, l, r, o, two_vals_val hv, .inl ⟨rfl, by
      unfold arithOp certcheck_mach.path_check.B_ADD mach_verify.segprod.B_ADD; rfl⟩⟩
  case Sub d l r o =>
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    exact ⟨d, l, r, o, two_vals_val hv, .inr (.inl ⟨rfl, by
      unfold arithOp certcheck_mach.path_check.B_SUB mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB; rfl⟩)⟩
  case Mul d l r o =>
    obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    exact ⟨d, l, r, o, two_vals_val hv, .inr (.inr ⟨rfl, by
      unfold arithOp certcheck_mach.path_check.B_MUL mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB; rfl⟩)⟩
  all_goals exfalso
  all_goals try exact absurd (Result.ok_injective h) (by simp)
  case Prim ds op args o =>
    dsimp only at h
    have hprim_else : ∀ {k : U32 × alloc.vec.Vec U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId},
        (do
          let b2 ← match op with
            | .TypeTest _ => ok false | .IsFunctionArity => ok false | .TestArity _ => ok false
            | .IsTaggedTuple _ _ => ok false | .IsNativeRecord _ => ok false | .IsRecordAccessible _ => ok false
            | .Cmp _ => ok false | .HasMapFields => ok false | .TupleSetElement _ => ok false
            | .UpdateRecord _ _ _ => ok false | .MapGetElements => ok true | .MapPutAssoc => ok false
            | .MapPutExact => ok false | .PutRecord _ _ _ => ok false | .GetRecordElements _ => ok false
            | .GetRecordField _ _ => ok false | .GetException => ok false | .CatchValue => ok false
            | .BuildStacktrace => ok false | .RawRaise => ok false | .ReRaise => ok false
            | .BsCreateBin _ _ _ => ok false | .BsMatch _ => ok false | .BsStartMatch => ok false
            | .BsGetTail => ok false | .BsSkip _ => ok false | .BsTestTail _ => ok false
            | .BsGetPosition => ok false | .BsSetPosition => ok false | .BsTestUnit _ => ok false
            | .BsUtf8Size => ok false | .BsUtf16Size => ok false | .BsWriteInteger _ _ _ _ => ok false
            | .BsWriteBinary _ _ _ => ok false | .BsWriteFloat _ _ _ _ => ok false
            | .BsWriteUtf8 => ok false | .BsWriteUtf16 _ => ok false | .BsWriteUtf32 _ => ok false
            | .BsAppend _ _ _ => ok false | .BsPrivateAppend _ _ => ok false | .BsInitWritable => ok false
            | .BsResize => ok false
          if b2 = true then do
            let o1 ← certcheck_mach.path_check.prim_query_key op
            match o1 with
            | some imm => do
              let v ← alloc.vec.CloneVec.clone BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone args
              ok (some (certcheck_mach.path_check.B_PRIM, imm, v))
            | none => ok none
          else ok none) = ok (some k) → k.1 = certcheck_mach.path_check.B_PRIM := by
      intro k hk
      obtain ⟨b, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
      split at hk
      swap
      · exact absurd (Result.ok_injective hk) (by simp)
      obtain ⟨o1, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
      cases o1 with
      | none => exact absurd (Result.ok_injective hk) (by simp)
      | some imm =>
        obtain ⟨v, -, hk⟩ := (bind_eq_ok _ _ _).mp hk
        exact congrArg Prod.fst (Option.some.inj (Result.ok_injective hk)).symm
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · split at h
      · split at h
        · split at h
          · obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
            have e := Option.some.inj (Result.ok_injective h); subst e
            exact absurd ia (by
              unfold IsAnyArith IsArith certcheck_mach.path_check.B_BS_START
                mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL; decide)
          · have h1 := hprim_else h; rw [h1] at ia
            exact absurd ia key_notAnyArith.2.2.2.2.2.1
        · have h1 := hprim_else h; rw [h1] at ia
          exact absurd ia key_notAnyArith.2.2.2.2.2.1
      · have h1 := hprim_else h; rw [h1] at ia
        exact absurd ia key_notAnyArith.2.2.2.2.2.1
    · split at h
      · split at h
        · split at h
          · split at h
            · obtain ⟨v, -, h⟩ := (bind_eq_ok _ _ _).mp h
              have e := Option.some.inj (Result.ok_injective h); subst e
              exact absurd ia (by
                unfold IsAnyArith IsArith certcheck_mach.path_check.B_BS_MATCH
                  mach_verify.segprod.B_ADD mach_verify.segprod.B_SUB mach_verify.segprod.B_MUL; decide)
            · have h1 := hprim_else h; rw [h1] at ia
              exact absurd ia key_notAnyArith.2.2.2.2.2.1
          · have h1 := hprim_else h; rw [h1] at ia
            exact absurd ia key_notAnyArith.2.2.2.2.2.1
        · have h1 := hprim_else h; rw [h1] at ia
          exact absurd ia key_notAnyArith.2.2.2.2.2.1
      · have h1 := hprim_else h; rw [h1] at ia
        exact absurd ia key_notAnyArith.2.2.2.2.2.1
  all_goals
    iterate 6 (try (rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h))
    have e := Option.some.inj (Result.ok_injective h)
    subst e
    first
      | exact absurd ia key_notAnyArith.1
      | exact absurd ia key_notAnyArith.2.1
      | exact absurd ia key_notAnyArith.2.2.1
      | exact absurd ia key_notAnyArith.2.2.2.1
      | exact absurd ia key_notAnyArith.2.2.2.2.1
      | exact absurd ia key_notAnyArith.2.2.2.2.2.2.1

/-- **A row with a non-collecting arithmetic barrier's key is an `Add` or a `Sub`** of the key's operands. -/
theorem key_arithRow {ins : BeamcCore.Opt.ssa.SsaInstr}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.barrier_key ins = ok (some key)) (ia : IsArith key.1) :
    ∃ d l r o, key.2.2.val = [l, r] ∧
      ((ins = .Add d l r o ∧ arithOp key.1 = .add) ∨ (ins = .Sub d l r o ∧ arithOp key.1 = .sub)) := by
  obtain ⟨d, l, r, o, hv, hk⟩ := key_arithRow_any h (.inl ia)
  rcases hk with h1 | h1 | ⟨-, hmul⟩
  · exact ⟨d, l, r, o, hv, .inl h1⟩
  · exact ⟨d, l, r, o, hv, .inr h1⟩
  · exfalso
    rcases ia with h' | h' <;> rw [h'] at hmul <;>
      simp [arithOp, mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB] at hmul

/-- **The row paired with any arithmetic barrier (`B_ADD`, `B_SUB`, `B_MUL`)** is the barrier's operation on terms,
with no overflow exit. -/
theorem arith_ins_any {ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {args : Slice U32} {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2))
    (nov : ar2.overflow = false) (bound : (absArena ar2).length < NONE)
    (hk : s3.kind = .Raising ∨ s3.kind = .Effect)
    (hkey : certcheck_mach.path_check.barrier_key ins = ok (some key)) (ia : IsAnyArith key.1) :
    ∃ d l r, ins = arithIns (arithOp key.1) d l r ∧ key.2.2.val = [l, r] ∧
      f.val_types.val[d.val]? = some .Term ∧ f.val_types.val[l.val]? = some .Term ∧
      f.val_types.val[r.val]? = some .Term := by
  obtain ⟨d, l, r, o, hv, hi⟩ := key_arithRow_any hkey ia
  have rel := instr_sym_realizes h nov bound
  have RR := rel.2.resolve_left (by rcases hk with hk | hk <;> simp [absInstrSym, absKind, hk])
  cases hrc : recipe f ins (args.val.map (·.val)) <;> rw [hrc] at RR <;> simp only [RecipeR] at RR
  case raising d' t u =>
    obtain ⟨l', r', hi', t1, t2, t3, -⟩ := recipe_raising_arith hrc
    rw [hasType_iff] at t1 t2 t3
    rcases hi with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : d = d' ∧ l = l' ∧ r = r' ∧ o = none := by simpa using hi'
      exact ⟨d, l, r, by rw [e]; rfl, hv, t1, t2, t3⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : d = d' ∧ l = l' ∧ r = r' ∧ o = none := by simpa using hi'
      exact ⟨d, l, r, by rw [e]; rfl, hv, t1, t2, t3⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ : d = d' ∧ l = l' ∧ r = r' ∧ o = none := by simpa using hi'
      exact ⟨d, l, r, by rw [e]; rfl, hv, t1, t2, t3⟩
  case effectExit d' x =>
    rcases recipe_effectExit hrc with ⟨m, fn, xs, hcb⟩ | ⟨ds, fn, xs, hcd, -⟩
    · rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hcb
    · rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hcd
  case effectExits ds x =>
    exfalso
    rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases o <;>
      simp only [recipe, extRecipe, baseRecipe] at hrc <;>
      (repeat' split at hrc) <;> simp_all
  case effect ds =>
    exfalso
    rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases o <;>
      simp only [recipe, extRecipe, baseRecipe] at hrc <;>
      (repeat' split at hrc) <;> simp_all
  all_goals (exfalso; rcases hk with hk | hk <;> simp_all [absInstrSym, absKind, InstrSym.other])

/-- **The row paired with an arithmetic barrier** is the barrier's operation on terms, with no overflow exit: a row
that has one is no barrier row (`Fallible`), and one of raw integers is pure. -/
theorem arith_ins {ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {args : Slice U32} {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.instr_sym ar1 f ins args = ok (s3, ar2))
    (nov : ar2.overflow = false) (bound : (absArena ar2).length < NONE)
    (hk : s3.kind = .Raising ∨ s3.kind = .Effect)
    (hkey : certcheck_mach.path_check.barrier_key ins = ok (some key)) (ia : IsArith key.1) :
    ∃ d l r, ins = arithIns (arithOp key.1) d l r ∧ key.2.2.val = [l, r] ∧
      f.val_types.val[d.val]? = some .Term ∧ f.val_types.val[l.val]? = some .Term ∧
      f.val_types.val[r.val]? = some .Term :=
  arith_ins_any h nov bound hk hkey (.inl ia)

open private arith isI64 valueType operation continuation from BeamcProofs.Opt.Extracted.CoreToFullSsa

/-- The row's code: the operation's boxed primitive on the two operands, no failure block. -/
theorem lowered_arith {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat} {entry : List BeamcCore.Opt.ssa.ValId}
    {link : BeamcProofs.Opt.Extracted.CoreToFullSsa.Link} (op : I64Op) {d l r : BeamcCore.Opt.ssa.ValId}
    (ty : f.val_types.val[d.val]? = some .Term) :
    BeamcProofs.Opt.Extracted.CoreToFullSsa.instr f base entry (arithIns op d l r) link =
      some (.prim ⟨op.boxedPrim, [l, r].map (operand entry), [slot entry d], none⟩) := by
  have raw : isI64 f d = false := by
    simp only [isI64, valueType, ty]
  have h : ∀ o : I64Op, arith f base entry o d l r none =
      some (.prim ⟨o.boxedPrim, [l, r].map (operand entry), [slot entry d], none⟩) := by
    intro o
    cases o <;> simp [arith, continuation, raw, operation, I64Op.boxedPrim]
  cases op
  · exact h .add
  · exact h .sub
  · exact h .mul

variable {X : CutCtx World} {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {σ : State World} {op : I64Op}
  {d l r : BeamcCore.Opt.ssa.ValId}

/-- The row in the source's code. -/
theorem arithRow_at (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k) (hk : sb.instrs.val[k]? = some (arithIns op d l r))
    (ty : X.f.val_types.val[d.val]? = some .Term) :
    (X.code.blocks σ.currentModule)[σ.frame.point.pc]? =
      some (.prim ⟨op.boxedPrim, [l, r].map (operand X.entry), [slot X.entry d], none⟩) := by
  obtain ⟨blk, rws, hb', hbe, hcode⟩ := rows
  obtain rfl : sb = blk := Option.some.inj (hb.symm.trans hb')
  obtain ⟨-, fwd, -⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨rw', hrw, lowered⟩ := fwd k _ hk
  have nc : NoCaughtEdge X.f X.base (arithIns op d l r) := by cases op <;> rfl
  have e : rw' = .prim ⟨op.boxedPrim, [l, r].map (operand X.entry), [slot X.entry d], none⟩ :=
    Option.some.inj ((instr_of_instrExt nc (by cases op <;> rfl) (by cases op <;> rfl) lowered).symm.trans
      (lowered_arith op ty))
  subst e
  rw [md, pc]
  exact hcode k _ hrw

/-- The source's step at the row. -/
theorem step_arithRow (rows : RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (hb : X.f.blocks.val[b]? = some sb) (md : σ.currentModule = X.m)
    (pc : σ.frame.point.pc = blockPc X.f X.base b + k) (hk : sb.instrs.val[k]? = some (arithIns op d l r))
    (ty : X.f.val_types.val[d.val]? = some .Term) :
    FullSsa.step X.runtime X.code σ = FullSsa.execPrim X.runtime σ
      ⟨op.boxedPrim, [l, r].map (operand X.entry), [slot X.entry d], none⟩ := by
  rw [step_at (arithRow_at rows hb md pc hk ty)]
  rfl

/-- **A frame a silent run leads from to an arithmetic row holds no exception**: the row is no landing's (`CaughtPos`),
and a silent run keeps what the frame holds. -/
theorem arithRow_free (rows : ∀ b, b < X.f.blocks.val.length → RowsAt X.names X.code X.m X.f X.base X.entry X.link b)
    (at_ : (X.code.blocks σ.currentModule)[σ.frame.point.pc]? =
      some (.prim ⟨op.boxedPrim, [l, r].map (operand X.entry), [slot X.entry d], none⟩))
    {σ0 : State World} {tr : Trace} (run : ResVia (Quiet X.f X.base X.m) X.runtime X.code σ0 tr σ)
    (pk : ProcKeep σ0 σ) (h : CaughtPos X.code σ0) : σ0.frame.caught = none := by
  have nc : ∀ row, IsCheck row → row ≠ .prim ⟨op.boxedPrim, [l, r].map (operand X.entry), [slot X.entry d], none⟩ := by
    intro row c
    cases c <;> cases op <;> simp [I64Op.boxedPrim]
  have n : σ.frame.caught = none :=
    (h.quiet rows run pk).none_at_row at_ (fun c => nc _ c rfl) (fun _ _ => nofun) (fun _ => nofun)
  cases e : σ0.frame.caught with
  | none => rfl
  | some x =>
    have k := (via_some (fun _ q => quiet_no_land rows q) run e (h x.1 x.2 e)).1
    rw [n] at k
    cases k

/-- The operands are read where the source does not get stuck. -/
theorem arith_reads (hs : FullSsa.step X.runtime X.code σ = FullSsa.execPrim X.runtime σ
      ⟨op.boxedPrim, [l, r].map (operand X.entry), [slot X.entry d], none⟩)
    (ns : FullSsa.step X.runtime X.code σ ≠ .stuck) :
    ∃ vs, ([l, r].map (operand X.entry)).mapM (FullSsa.Operand.read σ.frame.regs) = some vs := by
  cases h : ([l, r].map (operand X.entry)).mapM (FullSsa.Operand.read σ.frame.regs) with
  | some vs => exact ⟨vs, rfl⟩
  | none =>
    exfalso
    apply ns
    rw [hs]
    simp only [FullSsa.execPrim, h]

/-- **The row's step**: the value in the destination, silently, or the exception, which no handler catches. -/
theorem step_arith (hs : FullSsa.step X.runtime X.code σ = FullSsa.execPrim X.runtime σ
      ⟨op.boxedPrim, [l, r].map (operand X.entry), [slot X.entry d], none⟩) {va vb : FullVal}
    (reads : ([l, r].map (operand X.entry)).mapM (FullSsa.Operand.read σ.frame.regs) = some [va, vb]) :
    (∀ v, arithRes op va vb = .ok v → FullSsa.step X.runtime X.code σ =
      .next [] (σ.advance.withRegs (σ.frame.regs.write (slot X.entry d) v))) ∧
    (∀ e, arithRes op va vb = .error e → σ.frame.handlers = [] →
      BeamcProofs.RouteB.Checker.RaiseFrom.RaisesFrom X.runtime X.code σ [] e σ) := by
  have ev : Prim.eval X.runtime σ.currentModule σ.process op.boxedPrim [va, vb] =
      match arithRes op va vb with
      | .ok value => .values [value] σ.process
      | .error exception => .failed exception σ.process := by
    rw [Prim.eval_boxedPrim, arithOutcome_eq_class]
    unfold arithRes
    cases arithClass (mixedArithmetic op.floatOp op.eval va vb) <;> rfl
  refine ⟨fun v hv => ?_, fun e he hf => ?_⟩
  · rw [hv] at ev
    rw [hs]
    simp only [FullSsa.execPrim, reads, ev]
    rfl
  · refine BeamcProofs.RouteB.Checker.RaiseFrom.low_of_unwind ?_ hf
    rw [he] at ev
    rw [hs]
    simp only [FullSsa.execPrim, reads, ev, BeamcProofs.Spec.FullSsa.Frame.tprepend_nil, State.raise]

/-- **A row that comes back lands** at the next row with the value in its destination. -/
theorem arith_lands (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ) {v : FullVal}
    (hs : FullSsa.step X.runtime X.code σ =
      .next [] (σ.advance.withRegs (σ.frame.regs.write (slot X.entry d) v))) :
    ∃ σ', BeamcProofs.Top.resumeStep (FullSsa.step X.runtime X.code) σ = .next [] σ' ∧
      SrcRet X.runtime X.code X.entry (arithIns op d l r) σ σ' ∧ ProcKeep σ σ' ∧
      σ'.frame.regs (slot X.entry d) = some v := by
  refine ⟨_, BeamcProofs.Top.resumeStep_next hs, ⟨rfl, rfl, fun h => ?_, fun d' hd => ?_,
    safeFrom_next safe (BeamcProofs.Top.resumeStep_next hs),
    fun _ _ _ h => (by cases op <;> cases h),
    fun _ _ _ h => (by cases op <;> cases h)⟩,
    ⟨rfl, rfl, rfl, rfl, id, fun _ => id⟩, ?_⟩
  · rw [arithIns_dests] at h
    cases h
  · rw [arithIns_dests] at hd
    obtain rfl : d = d' := by simpa using hd
    exact ⟨_, rfl⟩
  · simp [State.withRegs, RegFile.write]

end BeamcProofs.CertCheck.ArithStep

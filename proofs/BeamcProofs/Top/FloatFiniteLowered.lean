import BeamcProofs.Top.FloatFiniteProgram
import BeamcProofs.Top.ApplyFreeLiterals
import BeamcProofs.Top.ProgCheckedExports
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideOuter

/-!
# A certified run's lowered program is `FloatFinite` (`FLOAT-FINITE`)

The narrow check refuses a float that is not finite, as a pool node and as a `ConstFloatBits` row (`float_bits_finite`,
in `pool_node_narrow` and `refused_instr`), so every value of the literal table is `FloatFinite`
(`literal_floatFinite`) and every float constant of the core is finite (`constsFinite_of_narrow`). Certified lowering
adds checks and splits wide operations into rows of the same kind, so it writes no float constant of its own
(`lowered_all`). `programExt_lowOf_floatFinite` is the program the certified run executes.
-/

namespace BeamcProofs.Top.FloatFiniteLowered

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.LowerRt BeamcProofs.Spec
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.ApplyFree (forall₂_mem_right')
open BeamcProofs.Sim.FloatFinite
open BeamcProofs.Top.FloatFiniteProgram
open BeamcProofs.Top.ApplyFreeLiterals (mem_canonPairs)
open BeamcProofs.Top.General (lowOf)

/-! ## The narrow check -/

/-- `float_bits_finite` accepts only finite doubles. -/
theorem finite_of_float_bits_finite {bits : U64}
    (h : BeamcCore.Lift.ssa.program.float_bits_finite bits = ok true) :
    FiniteBits (UInt64.ofNat bits.val) := by
  unfold BeamcCore.Lift.ssa.program.float_bits_finite at h
  rw [BeamcProofs.ushr_lit bits 52 (by decide) (by decide) (by decide)] at h
  simp only [lift, bind_ok] at h
  have ne := Result.ok_injective h
  have small : bits.val < 2 ^ 64 := by have := bits.hBounds; simpa using this
  unfold FiniteBits
  rw [show (UInt64.ofNat bits.val).toNat = bits.val from by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt small, BeamcProofs.Sim.F64.exponent_ofNat]
  have lt : bits.val / 2 ^ 52 % 2048 < 2048 := Nat.mod_lt _ (by decide)
  by_contra big
  have eq : bits.val / 2 ^ 52 % 2048 = 2047 := by omega
  simp only [bne_iff_ne, ne_eq] at ne
  apply ne
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  have mask : (2047#u64 : U64).val = 2 ^ 11 - 1 := by decide
  rw [mask, Nat.and_two_pow_sub_one_eq_mod]
  show (bits.bv >>> 52).toNat % 2 ^ 11 = 2 ^ 11 - 1
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact eq

/-- A pool node the narrow check accepts is no infinity or NaN. -/
def NodeFinite (node : ssa.LitNode) : Prop :=
  ∀ bits, node = .FloatBits bits → FiniteBits (UInt64.ofNat bits.val)

theorem pool_node_narrow_finite {core : ssa.SsaProgram} {node : ssa.LitNode} {k : Usize}
    (h : BeamcCore.Lift.ssa.program.pool_node_narrow core node k = ok true) : NodeFinite node := by
  rintro bits rfl
  exact finite_of_float_bits_finite h

theorem pool_finite_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (h : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ∀ k (hk : k < core.literals.val.length), NodeFinite core.literals.val[k] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, p, hp, pge, -⟩ := Narrow.check_narrow_ok' h
  exact fun k hk => (NarrowLiterals.first_wide_pool_node_all (fun node _ => NodeFinite node)
    (fun hb => pool_node_narrow_finite hb) hp pge k hk).1

/-- A `ConstFloatBits` row the narrow check keeps is finite. -/
theorem kept_finite {core : ssa.SsaProgram} {vt : Slice ssa.ValType} {i : ssa.SsaInstr}
    (h : Narrow.Kept core vt i) : InstrFinite i := by
  rintro dst bits rfl
  unfold Narrow.Kept BeamcCore.Lift.ssa.program.refused_instr at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := Result.ok_injective h
  cases b
  · simp at hn
  · exact finite_of_float_bits_finite hb

theorem constsFinite_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (h : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) : ConstsFinite core :=
  fun f hf b hb i hi => kept_finite (((Narrow.check_narrow_ok h).2.1 f hf b hb).1 i hi)

/-! ## The literal table -/

theorem literalNodeSpec_floatFinite {pre : Array (Option FullVal)}
    (hpre : ∀ (j : Nat) (w : FullVal), pre[j]?.join = some w → w.FloatFinite) {node : ssa.LitNode}
    (hnode : NodeFinite node) {v : FullVal} (h : literalNodeSpec pre node = some v) : v.FloatFinite := by
  have child : ∀ (id : U32) (w : FullVal), pre[id.val]?.join = some w → w.FloatFinite :=
    fun id w hw => hpre _ w hw
  cases node with
  | Small n => simp only [literalNodeSpec] at h; cases h; exact .int _
  | BigInt neg bytes => simp only [literalNodeSpec] at h; cases h; exact .int _
  | Atom id => simp only [literalNodeSpec] at h; cases h; exact .atom _
  | Nil => simp only [literalNodeSpec] at h; cases h; exact .nil
  | FloatBits bits => simp only [literalNodeSpec] at h; cases h; exact .floatBits (hnode bits rfl)
  | Tuple ids =>
    simp only [literalNodeSpec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    refine .tuple fun x hx => ?_
    obtain ⟨id, -, hid⟩ := forall₂_mem_right' (List.mapM_eq_some_iff_forall₂.mp hvs) x hx
    exact child id x hid
  | Cons hd tl =>
    simp only [literalNodeSpec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact .cons (child hd a ha) (child tl b hb)
  | Binary bytes size =>
    simp only [literalNodeSpec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨b, -, rfl⟩ := h
    exact .bitstring _
  | Map keys values =>
    simp only [literalNodeSpec] at h
    split at h
    · cases h
    · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨pairs, hpairs, rfl⟩ := h
      have hp : ∀ q ∈ pairs, q.1.FloatFinite ∧ q.2.FloatFinite := by
        intro q hq
        obtain ⟨⟨k, w⟩, -, hkw⟩ := forall₂_mem_right' (List.mapM_eq_some_iff_forall₂.mp hpairs) q hq
        simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
          Option.some.injEq] at hkw
        obtain ⟨x, hx, y, hy, rfl⟩ := hkw
        exact ⟨child k x hx, child w y hy⟩
      have hc : ∀ q ∈ FullVal.canonPairs pairs, q.1.FloatFinite ∧ q.2.FloatFinite := by
        intro q hq
        unfold FullVal.canonPairs at hq
        rcases mem_canonPairs hq with hq | hq
        · exact hp q hq
        · cases hq
      exact .map (fun q hq => (hc q hq).1) (fun q hq => (hc q hq).2)
  | ExternalFun m f a =>
    simp only [literalNodeSpec] at h
    cases h
    exact .fn (fun _ hx => by cases hx)
  | NativeRecord m n _ fnames values =>
    simp only [literalNodeSpec] at h
    split at h
    · cases h
    · simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨fields, hfields, rfl⟩ := h
      refine .record fun q hq => ?_
      obtain ⟨⟨fid, w⟩, -, hq'⟩ := forall₂_mem_right' (List.mapM_eq_some_iff_forall₂.mp hfields) q hq
      simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at hq'
      obtain ⟨x, hx, rfl⟩ := hq'
      exact child w x hx

/-- **Every literal of a narrow program is `FloatFinite`.** -/
theorem literal_floatFinite {prog : BeamcCore.Lift.beam.BeamProgram} {core : ssa.SsaProgram}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) :
    ∀ i v, (programLink (funIndex := none) core).literal i = some v → v.FloatFinite := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro v hv
    cases hnode : core.literals.val[i]? with
    | none =>
      exfalso
      have hk : core.literals.val.length ≤ i := List.getElem?_eq_none_iff.mp hnode
      have : (literalTable core)[i]? = none :=
        Array.getElem?_eq_none (by rw [literalTable_size]; exact hk)
      simp only [programLink, this, Option.join] at hv
      cases hv
    | some node =>
      obtain ⟨pre, size, agree, slot⟩ := programLink_literal_slot hnode
      rw [slot] at hv
      have hk : i < core.literals.val.length := (List.getElem?_eq_some_iff.mp hnode).1
      have fine := pool_finite_of_narrow narrow i hk
      rw [Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hnode)] at fine
      refine literalNodeSpec_floatFinite (fun j w hw => ?_) fine hv
      by_cases hj : j < i
      · rw [agree j hj] at hw
        exact ih j hj w hw
      · have : pre[j]? = none := Array.getElem?_eq_none (by omega)
        rw [this] at hw
        cases hw

/-! ## Certified lowering writes no float constant -/

section Lowered
open BeamcCore.Mach BeamcProofs.Sim.SsaToMach BeamcProofs.Sim.SsaToMach.LowerRtSplitWide
open BeamcProofs.Sim.SsaToMach.LowerRtProgram BeamcProofs.Sim.SsaToMach.LowerRtProgram.DomainShape

/-- A property of rows that every row certified lowering writes has: a check, or a `Prim` that boxes no float. -/
structure WrittenRows (Q : ssa.SsaInstr → Prop) : Prop where
  check : ∀ i, IsCheck i → Q i
  prim : ∀ dsts op args fail, op ≠ .FloatBox → Q (.Prim dsts op args fail)

/-- `Q` of every row of a function. -/
def FunctionRows (Q : ssa.SsaInstr → Prop) (f : ssa.SsaFunction) : Prop :=
  ∀ b ∈ f.blocks.val, ∀ i ∈ b.instrs.val, Q i

theorem written_finite : WrittenRows InstrFinite where
  check i h := by rintro _ _ rfl; exact False.elim h
  prim _ _ _ _ _ := by intro _ _ e; cases e

/-- The row boxes no float register. -/
def NoFloatBox (i : ssa.SsaInstr) : Prop := ∀ dsts args fail, i ≠ .Prim dsts .FloatBox args fail

theorem written_noFloatBox : WrittenRows NoFloatBox where
  check i h := by rintro _ _ _ rfl; exact False.elim h
  prim _ _ _ _ ne := by intro _ _ _ e; cases e; exact ne rfl

theorem map_put_not_box {op : ssa.PrimOp} {kind : U8} (h : lower_rt.map_put_kind op = ok kind)
    (nz : kind.val ≠ 0) : op ≠ .FloatBox := by
  rintro rfl
  simp only [lower_rt.map_put_kind] at h
  cases Result.ok_injective h
  exact nz rfl

/-- A checked chunk of a wide operation is `Prim` rows, none of which boxes a float. -/
theorem chunk_prims {ins : ssa.SsaInstr} {rows : Slice ssa.SsaInstr} {n0 : Usize} {types : Slice ssa.ValType}
    (h : lower_rt.split_chunks_ok ins rows n0 types = ok true) :
    ∀ r ∈ rows.val, ∃ dsts op args fail, r = ssa.SsaInstr.Prim dsts op args fail ∧ op ≠ .FloatBox := by
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨dsts, op, args, fail, -, c⟩ := Check.split_chunks_ok_cases h
  rcases c with ⟨kind, hkind, nz, hc⟩ | ⟨size, idxs, inplace, -, hc⟩ | ⟨-, hc⟩
  · obtain ⟨_, _, _, _, ⟨P, _, _, each⟩, _⟩ := Check.map_put_chain_ok_spec hkind nz hc
    obtain ⟨⟨rd, ra, e, _⟩, _⟩ := each k hk
    exact ⟨_, _, _, _, e, map_put_not_box hkind nz⟩
  · obtain ⟨_, _, _, _, ⟨P, _, _, each⟩, _⟩ := Check.update_record_chain_ok_spec hc
    obtain ⟨rd, ri, inpl, ra, e, _⟩ := each k hk
    exact ⟨_, _, _, _, e, by simp⟩
  · obtain ⟨odd, _, _, Q, _, leads, hL, ⟨rd, ra, mid, _⟩, _⟩ := Check.map_get_chunks_ok_spec hc
    rcases Nat.lt_trichotomy k (rows.val.length / 2) with lt | eq | gt
    · obtain ⟨⟨_, _, ⟨rd, ra, e, _⟩, _⟩, _⟩ := leads k lt
      exact ⟨_, _, _, _, e, by simp⟩
    · subst eq
      exact ⟨_, _, _, _, mid, by simp⟩
    · obtain ⟨⟨_, _, _, ⟨rd, ra, e, _⟩, _⟩, _⟩ := leads (k - rows.val.length / 2 - 1) (by omega)
      have at_ : rows.val.length / 2 + 1 + (k - rows.val.length / 2 - 1) = k := by omega
      simp only [at_] at e
      exact ⟨_, _, _, _, e, by simp⟩

theorem splitRows_all {Q : ssa.SsaInstr → Prop} (written : WrittenRows Q) {V : List ssa.ValType} {t0 t : Nat} {old new : List ssa.SsaInstr}
    (r : Outer.SplitRows V t0 old new t) (h : ∀ i ∈ old, Q i) : ∀ i ∈ new, Q i := by
  induction r with
  | nil => exact h
  | keep i _ ih =>
    intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact ih (fun k hk => h k (List.mem_append_left _ hk)) j hj
    · exact h j (List.mem_append_right _ hj)
  | split i chunk types n0 _ _ _ _ ok ih =>
    intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact ih (fun k hk => h k (List.mem_append_left _ hk)) j hj
    · obtain ⟨_, _, _, _, rfl, ne⟩ := chunk_prims ok j (by simpa [alloc.vec.Vec.deref] using hj)
      exact written.prim _ _ _ _ ne

theorem certifiedSplit_all {Q : ssa.SsaInstr → Prop} (written : WrittenRows Q) {f g0 : ssa.SsaFunction}
    {all : U32} (cs : CertifiedSplit f all g0) (h : FunctionRows Q f) : FunctionRows Q g0 := by
  rcases cs with ⟨-, rfl⟩ | ⟨-, -, -, -, hsplit⟩
  · exact h
  · obtain ⟨-, -, -, -, -, -, -, -, len, T, -, -, rows⟩ := Outer.split_checked_spec hsplit
    intro b hb
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have hk' : k < f.blocks.val.length := by omega
    exact splitRows_all written (rows k hk' hk).2 (h _ (List.getElem_mem hk'))

/-- Certified lowering of one function keeps such a property of its rows. -/
theorem certified_all {Q : ssa.SsaInstr → Prop} (written : WrittenRows Q) {f : ssa.SsaFunction} {all : U32} {mode : U64} {lf : lower_rt.LowFunction}
    (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_function_with_atom_mode f all mode = ok (.Ok lf)) (h : FunctionRows Q f) :
    FunctionRows Q lf.ssa := by
  obtain ⟨g0, cs, withReds, inserted, rebuilt, -⟩ := lower_function_certified cert run
  have h0 := certifiedSplit_all written cs h
  have moved := (certified_function_shape inserted rebuilt).2.2.1
  intro b hb i hi
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  obtain ⟨_, _, _, _, each⟩ := moved.rows k _ (List.getElem?_eq_getElem hk)
  rcases each i hi with check | ⟨rf, hrf, mem⟩
  · exact written.check i check
  · exact h0 rf hrf i mem

theorem lowered_all {Q : ssa.SsaInstr → Prop} (written : WrittenRows Q) {p : ssa.SsaProgram} {target : Target} {mode : U64} {low : lower_rt.LowProgram}
    (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_program_mode p target mode = ok (.Ok low))
    (h : ∀ f ∈ p.functions.val, FunctionRows Q f) : ∀ lf ∈ low.functions.val, FunctionRows Q lf.ssa := by
  obtain ⟨_, _, len, each⟩ := lower_program_functions run
  intro lf hlf
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hlf
  have hp : i < p.functions.val.length := by omega
  exact certified_all written cert (each i hi hp) (h _ (List.getElem_mem hp))

end Lowered

/-- **The certified run's lowered program is `FloatFinite`**: the program `programExt (lowOf st)` that the headline
runs has no constant that is an infinity or a NaN, in an operand, a literal or a record default. -/
theorem programExt_lowOf_floatFinite {mode : Std.U64} [CertMode mode] {raw : List (Slice Std.U8)}
    {target : Target} {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st)
    {external : FullMachine.Exports} {funIndex : Option FunIndexTable} {code : FullSsa.Program}
    (built : programExt (lowOf st) external funIndex = some code) : Program.FloatFinite code := by
  have cert : certified mode = true := CertMode.certified
  have hq : st.optimized = st.core := General.optimized_eq_core compiled.optimized cert
  have narrow : BeamcCore.Lift.ssa.program.check_narrow st.beam st.core true = Result.ok (.Ok ()) := by
    have h := compiled.narrow
    rw [cert] at h
    exact h
  have hl : literalTable (lowOf st) = literalTable st.core :=
    literalTable_congr (by simp [lowOf, Top.loweredProgram, hq])
  have consts : ConstsFinite (lowOf st) := by
    intro f hf
    rw [General.lowOf_functions, General.fnsOf] at hf
    obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hf
    exact lowered_all (p := st.optimized) written_finite (CertMode.lowerRt (mode := mode)) compiled.lowered
      (by rw [hq]; exact constsFinite_of_narrow narrow) lf hlf
  refine programExt_floatFinite_of (fun i v hv => literal_floatFinite narrow i v ?_) consts built
  simp only [programLink] at hv ⊢
  rw [hl] at hv
  exact hv

/-- **A certified run's program boxes no float register**: no row of it is a `FloatBox`, the one `make_float` of
beamrt with no check of its own (`prim.rs` `float_box`). -/
theorem lowOf_noFloatBox {mode : Std.U64} [CertMode mode] {raw : List (Slice Std.U8)}
    {target : Target} {witness : witness.ProgramWitness} {extra : Slice ssa.FuncId} {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) :
    ∀ f ∈ (lowOf st).functions.val, FunctionRows NoFloatBox f := by
  have cert : certified mode = true := CertMode.certified
  have hq : st.optimized = st.core := General.optimized_eq_core compiled.optimized cert
  have narrow : BeamcCore.Lift.ssa.program.check_narrow st.beam st.core true = Result.ok (.Ok ()) := by
    have h := compiled.narrow
    rw [cert] at h
    exact h
  intro f hf
  rw [General.lowOf_functions, General.fnsOf] at hf
  obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hf
  refine lowered_all (p := st.optimized) written_noFloatBox (CertMode.lowerRt (mode := mode)) compiled.lowered ?_ lf hlf
  rw [hq]
  rintro g hg b hb i hi dsts args fail rfl
  rcases Narrow.kept_prim (((Narrow.check_narrow_ok narrow).2.1 g hg b hb).1 _ hi) with
    ⟨⟨_, e⟩, _⟩ | ⟨⟨_, e⟩ | e | ⟨_, e⟩ | ⟨_, _, e⟩ | e, _⟩ | ⟨_, e, _⟩ | ⟨e | e | ⟨_, _, _, e⟩, _⟩ | ⟨e, _⟩ | ⟨e, _, _⟩ | ⟨_, e, _⟩ | ⟨_, _, _, e, _⟩ |
    ⟨_, ⟨⟨e | e⟩, _⟩ | ⟨⟨e | e | e⟩, _⟩ | ⟨e, _⟩ | ⟨e, _⟩⟩ <;>
    simp_all

end BeamcProofs.Top.FloatFiniteLowered

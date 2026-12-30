import BeamcProofs.CertCheck.BifCmpEff
import BeamcProofs.CertCheck.BranchFactsOf
import BeamcProofs.CertCheck.EnvSideLit
import BeamcProofs.CertCheck.SameArgs
import BeamcProofs.CertCheck.SrcOff

/-!
# The operands of a runtime comparison are terms (TERMCMP-OPERAND-WORDS; P1)

An accepted `B_BIFCMP` step passed `cmp_operands_ok`: each of the barrier's first two resolved argument nodes is a known
term of the walk's state, a tagged immediate or a literal's address (`operand_known`).

* `imm_repr`: a word `is_immediate_term` accepts represents a small integer, a local pid or port, `[]` or an atom.
* `literal_leaf`: a word `is_literal` accepts is a `Literal` node.
* `known_repr`: so a known term's word represents a value in the walk's view: a `Term` value's leaf by the coherent
  valuation, a pinned node by `ViewFacts`, a field of a term's object by `FieldVal`, an immediate by its bits,
  a literal's address by the image (`EnvSideLit.lit_term`).
* `bifcmp_args`: the producer reads the two nodes from the registers of C arguments 1 and 2.
* `operands_repr`: at the walk's `InvBody`, the machine's arguments 1 and 2 represent values in the machine's heap view.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CmpOperands

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.AddSound (Grows)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.LiveWalk (grows_trans ovf_of_grows)
open BeamcProofs.CertCheck.SegprodSound (PinInv WFC XA reg_writes)
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.Sim (FullRepr HeapView)
open BeamcProofs.SsaSym.W
open BeamcProofs.Spec FullMachine

/-! ## Immediates -/

theorem and15_val (c : U64) : (c &&& 15#u64).val = c.val % 16 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod c.val 4

theorem and63_val (c : U64) : (c &&& 63#u64).val = c.val % 64 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod c.val 6

/-- A word whose low four bits are set is the small integer above them. -/
theorem small_repr {h : HeapView} {n : Nat} (lt : n < 2 ^ 64) (t : n % 16 = 15) :
    ∃ v, FullRepr h (BitVec.ofNat 64 n) v := by
  let k : Int := if n / 16 < 2 ^ 59 then (n / 16 : Nat) else (n / 16 : Nat) - 2 ^ 60
  have hk : IsFixnum k := by
    unfold IsFixnum fixMin fixMax
    simp only [k]
    split <;> omega
  have r := BeamcProofs.Sim.fullRepr_small (h := h) hk
  have e : BitVec.ofNat 64 (encodeSmall k).toNat = BitVec.ofNat 64 n := by
    have e1 : BitVec.ofNat 64 (encodeSmall k).toNat = BitVec.ofInt 64 (k * 16 + 15) := by
      unfold encodeSmall
      show BitVec.ofNat 64 (UInt64.ofNat ((k * 16 + 15) % 2 ^ 64).toNat).toNat = _
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, UInt64.toNat_ofNat']
      omega
    rw [e1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    simp only [k]
    split <;> omega
  rw [e] at r
  exact ⟨_, r⟩

/-- **A word `is_immediate_term` accepts represents a value**, in any view. -/
theorem imm_repr {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {x : U32}
    (h : certcheck_mach.is_immediate_term ar x = ok true) :
    ∃ c, ar.nodes.val[x.val]? = some (.Imm c) ∧ ∀ hv : HeapView, ∃ v, FullRepr hv (BitVec.ofNat 64 c.val) v := by
  unfold certcheck_mach.is_immediate_term at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  cases n
  case Imm c =>
    refine ⟨c, BeamcProofs.CertCheck.ArenaOk.get_ok hn, fun hv => ?_⟩
    simp only [lift, bind_ok, abi.TAG_IMMED2_MASK, abi.TAG_SMALL_MASK, abi.TAG_SMALL, abi.TAG_PID, abi.TAG_PORT,
      abi.TERM_NIL, abi.TAG_ATOM] at h
    have lt : c.val < 2 ^ 64 := c.bv.isLt
    split at h
    · rename_i e
      have := congrArg UScalar.val e
      rw [and15_val] at this
      exact small_repr lt this
    split at h
    · rename_i e
      have t : c.val % 64 = 3 := by
        have := congrArg UScalar.val e
        rwa [and63_val] at this
      refine ⟨_, .legacy ⟨.pid (c.val / 64), ?_, rfl⟩ rfl⟩
      have : BeamcProofs.Sim.wordU (BitVec.ofNat 64 c.val) = encodePid (c.val / 64) := by
        unfold BeamcProofs.Sim.wordU encodePid
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
        congr 1; omega
      rw [this]
      exact .pid (by omega)
    split at h
    · rename_i e
      have t : c.val % 64 = 7 := by
        have := congrArg UScalar.val e
        rwa [and63_val] at this
      have r : FullRepr hv (BitVec.ofNat 64 (c.val / 64 * 64 + 7)) _ := .port (by omega)
      rw [show c.val / 64 * 64 + 7 = c.val by omega] at r
      exact ⟨_, r⟩
    split at h
    · rename_i e
      subst e
      exact ⟨_, BeamcProofs.Sim.fullRepr_nil⟩
    split at h
    · rename_i e
      have t : c.val % 64 = 11 := by
        have := congrArg UScalar.val e
        rwa [and63_val] at this
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      have s6 : abi.IMMED2_SHIFT.val = 6 := by unfold abi.IMMED2_SHIFT; rfl
      rw [BeamcProofs.ushr_u_ok c abi.IMMED2_SHIFT (by rw [s6]; decide)] at hi
      have e := Result.ok_injective hi
      subst e
      have tn : (c.bv >>> abi.IMMED2_SHIFT.val).toNat = c.val / 64 := by
        rw [s6, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        rfl
      have le : (c.bv >>> abi.IMMED2_SHIFT.val).toNat ≤ 4294967295 := by
        have := of_decide_eq_true (Result.ok_injective h)
        exact this
      rw [tn] at le
      have hid : c.val / 64 < 2 ^ 32 := by omega
      have r := BeamcProofs.Sim.fullRepr_atom (h := hv) hid
      rw [encodeAtom_toNat _ hid, show c.val / 64 * 64 + 11 = c.val by omega] at r
      exact ⟨_, r⟩
    · cases Result.ok_injective h
  all_goals cases Result.ok_injective h

/-! ## The check -/

/-- `is_literal`: the node is a literal's address. -/
theorem literal_leaf {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {x : U32}
    (h : certcheck_mach.is_literal ar x = ok true) : ∃ n, ar.nodes.val[x.val]? = some (.Literal n) := by
  unfold certcheck_mach.is_literal at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hx := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  cases n
  case Literal n => exact ⟨n, hx⟩
  all_goals cases Result.ok_injective h

/-- A known term: not `NONE`, and in `st.terms` (and no raw stack trace), a field of a term's object, an immediate, or a
literal's address. -/
theorem known_cases {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {x : U32}
    (h : certcheck_mach.is_known_term ar st x = ok true) :
    x ≠ ssa_sym.sym.NONE ∧ (x ∈ st.terms.val ∨ certcheck_mach.is_field ar st x = ok true ∨
      certcheck_mach.is_immediate_term ar x = ok true ∨ certcheck_mach.is_literal ar x = ok true) := by
  unfold certcheck_mach.is_known_term at h
  split at h
  swap
  · cases Result.ok_injective h
  rename_i hne
  refine ⟨by simpa using hne, ?_⟩
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | true => exact .inr (.inr (.inl hb))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b1 with
    | true => exact .inr (.inr (.inr hb1))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
      cases b2 with
      | true => exact .inr (.inl hb2)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b3 with
        | false => cases Result.ok_injective h
        | true =>
          have := BeamcProofs.CertCheck.Region.contains_mem hb3
          rw [BeamcProofs.Ssa.deref_val] at this
          exact .inl this

/-- **`cmp_operands_ok`**: the first two arguments are known terms. -/
theorem operand_known {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {xs : Slice U32}
    (h : certcheck_mach.cmp_operands_ok ar st xs = ok true) :
    ∀ j, j < 2 → ∃ hj : j < xs.val.length, certcheck_mach.is_known_term ar st xs.val[j] = ok true := by
  unfold certcheck_mach.cmp_operands_ok at h
  dsimp only at h
  split at h
  swap
  · cases Result.ok_injective h
  obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨l0, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | false => cases Result.ok_injective h
  | true =>
    obtain ⟨y, hy, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨l1, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hy
    intro j hj
    rcases j with _ | _ | j
    · exact ⟨l0, hb⟩
    · exact ⟨l1, h⟩
    · omega

/-! ## The producer's argument nodes -/

/-- **The first two arguments of a `B_BIFCMP` barrier** are the nodes the producer read from the registers of C
arguments 1 and 2, in arenas its call only grows. -/
theorem bifcmp_args {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA} {k : U32} {pos : Usize}
    {sp sp' : I64} {start : Usize} {on_path on' : alloc.vec.Vec U32} {first prev first' prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {o : mach_verify.segprod.Op}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .BifCmp k) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    ∃ v args ro ws, o = .Step (.Barrier mach_verify.segprod.B_BIFCMP v args ro) ws ∧ p' = p ∧
      ∀ j, j < 2 → ∃ (hj : j < args.val.length) (r : U8) (a b : XA), p.ri.args.val[1 + j]? = some r ∧
        mach_verify.segprod.reg p a r sp = ok (args.val[j], b) ∧ Grows b ar' := by
  obtain ⟨rfl, -, a3, ex, x, y, z, a1, a2, ar1, ar2, ar3, ws0, ar4, n, i4, ar5, q, ws1, args, v,
    -, -, ha1, ha2, hx, hy, hz, hcc, e, -, -, hint, hsp, -, -, hargs, -, ho⟩ :=
    BeamcProofs.RouteB.E2.one_op_bifCmp h
  have g5 : Grows ar5 ar' := BeamcProofs.CertCheck.SegprodTrace.sp_node_grows hsp
  have g4 : Grows ar4 ar' := grows_trans (BeamcProofs.CertCheck.AddSound.intern_grows hint) g5
  have g3 : Grows ar3 ar' :=
    grows_trans (BeamcProofs.CertCheck.SegprodTrace.call_clobbers_pinned_kept_grows hcc) g4
  have g2 : Grows ar2 ar' := grows_trans (BeamcProofs.CertCheck.SegprodTrace.reg_grows hz) g3
  have g1 : Grows ar1 ar' := grows_trans (BeamcProofs.CertCheck.SegprodTrace.reg_grows hy) g2
  refine ⟨v, args, _, ws1, ho, rfl, fun j hj => ?_⟩
  rcases j with _ | _ | j
  · exact ⟨by rw [hargs]; simp, a1, ar, ar1, ha1, by simpa only [hargs, List.getElem_cons_zero] using hx, g1⟩
  · exact ⟨by rw [hargs]; simp, a2, ar1, ar2, ha2,
      by simpa only [hargs, List.getElem_cons_succ, List.getElem_cons_zero] using hy, g2⟩
  · omega

/-! ## At the walk -/

section Walk
variable {World : Type}

/-- **A known term's word represents a value in the walk's view.** `ar1`, `st1`: the walk's state `y` after the
barrier's arguments are resolved, which only grows the arena and keeps the terms. -/
theorem known_repr (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {σs : State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (hA : Accepted X pi ci ar0 w0)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : BeamcProofs.CertCheck.PendPin.Rets} {ep : Nat}
    {rv : Std.U32 → FullVal → Prop} (src : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv)
    (lane : BeamcProofs.CertCheck.VnLane.VnLane vn)
    (nf : BeamcProofs.CertCheck.FactDefs.NodeFacts y.1 y.2.1 vn) {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st1 : certcheck_mach.MState} (pre : y.1.nodes.val <+: ar1.nodes.val) (terms : st1.terms = y.2.1.terms)
    (kept : BeamcProofs.CertCheck.FactDefs.FactsKept y.2.1 st1) (fa : Facts ar1)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {npin : Nat → Option (BitVec 64)} {E : WEnv}
    {ρ : Nat → BitVec 64} (known : ViewFacts X.f Zn npin y.1 y.2.1 E.view) (pv : PathVal (wArena ar1) E ρ)
    (cv : BeamcProofs.CertCheck.LiveWalk.Cov E.live ar1 st1)
    (pn : BeamcProofs.CertCheck.Walk.Pinned npin ar1.nodes.val.length ρ) (evn : E.valNode = vn)
    {m : BeamcProofs.Sim.Memory} (hm : E.memAt st1.epoch.val = some m)
    (vw : ∀ a w, E.view.stable a = some w → BeamcProofs.Sim.Memory.words m a = some w)
    (lit : ∀ (i : Nat) n, ar1.nodes.val[i]? = some (.Literal n) → ∃ v, FullRepr E.view (ρ i) v) {x : U32}
    (h : certcheck_mach.is_known_term ar1 st1 x = ok true) : ∃ v, FullRepr E.view (ρ x.val) v := by
  have held : ∀ b ∈ st1.terms.val, ∃ v, FullRepr E.view (ρ b.val) v ∧
      BeamcProofs.CertCheck.FactDefs.ObjFacts st1 b v := fun b hb => by
    obtain ⟨v, hr, ho⟩ := BeamcProofs.CertCheck.BranchFactsOf.term_repr R gcG hA ht hy src lane nf pre fa known pv cv pn
      evn (terms ▸ hb) hb
    exact ⟨v, hr, ho.keep kept⟩
  rcases (known_cases h).2 with hx | hf | hi | hl
  · obtain ⟨v, hr, -⟩ := held x hx
    exact ⟨v, hr⟩
  · exact BeamcProofs.CertCheck.FieldVal.isField_repr hf pv hm vw held
  · obtain ⟨k, hk, r⟩ := imm_repr hi
    have hw : (wArena ar1)[x.val]? = some (.Imm k) := by
      have := BeamcProofs.CertCheck.Rebuild.w_plain hk (by simp [decodeLeaf])
      simpa [ofExtracted] using this
    rw [pv.imm _ _ hw]
    exact r _
  · obtain ⟨n, hn⟩ := literal_leaf hl
    exact lit _ n hn

/-- **The machine's arguments 1 and 2 at an accepted `B_BIFCMP` step represent values** in the machine's heap view.
`hr`, `hok`: the iteration resolved the barrier's arguments and accepted the operands; `hreg`: the producer read the two
nodes from the registers `r`; `hrc`, `hrs`: the context and stack registers hold the walk's entry words; `hi`: the walk
stops there with a `Gc` event, so the path has its source (`srcPart_of_stop`). -/
theorem operands_repr (R0 : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {σs : State World}
    (lk : X.LinkOk) (lf : X.LitFacts)
    {σt : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hy : y.2.2.2.2 = true) (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {k : Std.U32} (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Gc k, false))
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Usize → BeamcProofs.CertCheck.PendPin.PathCm} {ma : Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT) (hseen : seen X W ci σt y = σt)
    {xs a : alloc.vec.Vec U32} {A0 : BeamcCore.Opt.ssa_sym.sym.Arena} {S0 : certcheck_mach.MState}
    (hr : certcheck_mach.resolve_all y.1 y.2.1 (alloc.vec.Vec.deref xs) = ok (a, A0, S0))
    (hok : certcheck_mach.cmp_operands_ok A0 S0 (alloc.vec.Vec.deref a) = ok true) (fa : Facts A0)
    (lin : BeamcProofs.RouteB.Cut.Word.LitsIn X.linked A0)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena A0))
    {p : mach_verify.segprod.Prod} {sp : I64} {arF : XA} (room : arF.overflow = false)
    (grow : arF.nodes.val <+: y.1.nodes.val)
    (hrc : σt.m.regs p.ri.ctx.val = pin.ctx) (hrs : σt.m.regs p.ri.sp.val = pin.sp + sp.bv) {r : Nat → U8}
    (hreg : ∀ j, j < 2 → ∃ (hj : j < xs.val.length) (a b : XA),
      mach_verify.segprod.reg p a (r j) sp = ok (xs.val[j], b) ∧ Grows b arF) :
    ∀ j, j < 2 → ∃ v, FullRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (σt.m.regs (r j).val) v := by
  obtain ⟨Zn, vn, npin, co, -, ⟨-, vnl, -, hnf, -⟩, -, -, src, -⟩ := hb
  replace src := srcPart_of_stop R0 ht hpc hsg hi (.inr (.inl ⟨_, rfl⟩)) src
  have nf : BeamcProofs.CertCheck.FactDefs.NodeFacts y.1 y.2.1 vn := by
    rcases hnf with nf | ⟨hss, hso⟩
    · exact nf
    · exact absurd hso (not_srcOff_of_stop R0 ht hpc hsg hi (.inr (.inl ⟨_, rfl⟩)) hss)
  rw [hseen] at co
  have ss := BeamcProofs.CertCheck.CovIter.sstep_resolveAll (Reads.ofState σt.m) hr
  have pre : y.1.nodes.val <+: A0.nodes.val := ss.1.1.1
  have terms : S0.terms = y.2.1.terms := ss.1.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, E, ρ, φ, hc, -, cv, -, -, vw, -, -, -, evn, pn, hp⟩ :=
    (BeamcProofs.CertCheck.Walk.chain_resolveAll (lits := psT.lits) (Reads.ofState σt.m) hr).2.2 fa nnv
      (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) co
  obtain ⟨hl, hg⟩ := BeamcProofs.CertCheck.SameArgs.resolveAll_good (Reads.ofState σt.m) hr
  intro j hj
  obtain ⟨ha, kn⟩ := operand_known hok j hj
  have ha' : j < a.val.length := by simpa [alloc.vec.Vec.deref] using ha
  have kn' : certcheck_mach.is_known_term A0 S0 a.val[j] = ok true := by
    simpa [alloc.vec.Vec.deref] using kn
  obtain ⟨hx, a1, b1, hrg, gb⟩ := hreg j hj
  have hx' : j < (alloc.vec.Vec.deref xs).val.length := by simpa [alloc.vec.Vec.deref] using hx
  have good := hg j ha' hx' (known_cases kn').1
  have wr := (reg_writes hrg).2 A0 fa.1 (gb.1.trans (grow.trans pre)) (ovf_of_grows gb room) fa.2.2.2.1 E ρ σt.m
    hc.pv ⟨hrc.trans hp.1.1.2.2.symm, by rw [hrs, hp.1.1.2.1]⟩
  have wr' : BeamcProofs.RouteB.Checker.MachStepEffect.Writes (wArena A0) E (Reads.ofState σt.m)
      (alloc.vec.Vec.deref xs).val[j] (σt.m.regs (r j).val) := by
    simpa [alloc.vec.Vec.deref] using wr
  have word : ρ a.val[j].val = σt.m.regs (r j).val := by
    rw [BeamcProofs.CertCheck.Rebuild.good_word good wr'.tree wr'.not_flags hc]
    exact wr'.eval hc.pv
  obtain ⟨m, hm, hw⟩ := hp.2.view
  have hep : S0.epoch = y.2.1.epoch := ss.1.2.2.2.2.1
  rw [hp.2.epoch, ← hep] at hm
  have lit : ∀ (i : Nat) n, A0.nodes.val[i]? = some (.Literal n) → ∃ v, FullRepr E.view (ρ i) v := by
    intro i n hn
    have hw : (wArena A0)[i]? = some (.Literal n) := by
      have := BeamcProofs.CertCheck.Rebuild.w_plain hn (by simp [decodeLeaf])
      simpa [ofExtracted] using this
    exact lit_term lk lf hp.1.2 hp.2.sees (lin i n hn) (hc.pv.literal i n hw)
  obtain ⟨v, hv⟩ := known_repr R0 gcG hA ht hy src vnl nf pre terms
    (.of_eq (BeamcProofs.CertCheck.TagsWalk.step_facts ss.1).1) fa hp.2.known.1 hc.pv cv pn evn hm hw lit kn'
  rw [word] at hv
  exact ⟨v, hv.mono vw⟩

end Walk

end BeamcProofs.CertCheck.CmpOperands

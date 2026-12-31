import BeamcProofs.RouteB.Checker.CutBoot
import BeamcProofs.SsaSym.Typed

/-!
# SELF-TAIL-ENTRY: a direct tail call to the running function is the edge to its entry block

`self_tail_entry` (rule 8, `RULES.md` SELF-TAIL-ENTRY) answers `Edge 0 a` on the terminator
`TailCallDirect f.id vs` of `f`. The source machine does not jump there: it replaces the frame by a
fresh frame of `f` at its first row. This file proves that the two agree.

* `tailCall_self_entry` (source side): the lowered terminator takes one step, whose trace erases to
  `[]`, to the state written out in `selfEntry`: module and stack kept, pc at `f`'s base, the
  registers the call's values, no handler, the process charged one reduction.
* `src_term_selfTail` (walk side): when `src_term` answers `Edge t a` on a `TailCallDirect`, the
  callee is `f`, `t` is block 0, the source takes that step, and the symbol `a[q]` denotes the
  register of block 0's `q`-th parameter in the new state. Argument and parameter have the same
  declared type (`WfTyped`, from `opt::wf::check_function`; the walk itself compares the count only).
* `selfTail_start`: the next path, from block 0's label cut, starts with an environment that denotes
  the new state's registers at `(0, 0)` (`EnvDenote`), is typed, and gives each parameter the value
  of its symbol `a[q]`.

**Premises about the program**: `link.callee f.id = some (f, base)` (the link table's entry for `f`),
and `sigs.params f.id = some f.param_types` (`sigsOf` of the program that holds `f`). The new frame
has no handler whatever the old one had; that the *old* frame has none is needed by the relation
that keeps the target's frame, not here. Reductions are not related (RULES.md).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.SelfTail

open BeamcCore.Opt
open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs)

variable {World : Type}

/-! ## The source step -/

/-- The state a tail call to a function at `pc` of the running module enters, with `values` as its
arguments. -/
def selfEntry (runtime : Runtime World) (s : State World) (pc : Nat) (values : List FullVal) :
    State World :=
  ⟨⟨⟨s.currentModule, pc⟩, fun r => values[r]?, [], none⟩, s.stack, (s.charge runtime 1).2.process⟩

theorem callLocal_tail (runtime : Runtime World) (s : State World) (pc : Nat)
    (values : List FullVal) :
    callLocal runtime s pc values .tail =
      .next (s.charge runtime 1).1 (selfEntry runtime s pc values) := by
  change TracedStep.next ((s.charge runtime 1).1 ++ []) _ = _
  rw [List.append_nil]
  rfl

/-- The lowered self tail call is a native or a worker call to `f`'s base with the operands of the
argument list: never an import, since `f` is in its own module. -/
theorem selfTail_lowered {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {loc : ssa.FuncId → Option Nat} {link : Link} {vs : alloc.vec.Vec ssa.ValId} {lt : Term}
    (callee : link.callee f.id = some (f, base))
    (lowered : term f base entry loc (.TailCallDirect f.id vs) link = some lt) :
    lt = .callDirect base (vs.val.map (operand entry)) .tail ∨
      ∃ reps, lt = .callWorker base reps (vs.val.map (operand entry)) .tail := by
  have h := term_tailCallDirect callee lowered
  change (link.callee f.id).bind _ = _ at h
  rw [callee] at h
  change (if f.param_types.val.length ≠ vs.val.length then none else _) = _ at h
  split at h
  · cases h
  change (if (!true) = true then none else _) = some lt at h
  split at h
  · cases h
  cases conv : f.conv
  all_goals simp only [conv] at h
  case Boxed =>
    split at h
    · exact .inl (Option.some.inj h).symm
    · rename_i other
      exact absurd trivial other
  case UnboxedWorker =>
    split at h
    · cases h
    · obtain ⟨reps, -, e⟩ := Option.bind_eq_some_iff.mp h
      exact .inr ⟨reps, (Option.some.inj e).symm⟩

/-- **`tailCall_self_entry`**: a self tail call that is not stuck reads its arguments and enters
`f`'s first row in a fresh frame. -/
theorem tailCall_self_entry (runtime : Runtime World) (code : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {loc : ssa.FuncId → Option Nat}
    {link : Link} {vs : alloc.vec.Vec ssa.ValId} {lt : Term}
    (callee : link.callee f.id = some (f, base))
    (lowered : term f base entry loc (.TailCallDirect f.id vs) link = some lt)
    (nostuck : execTerm runtime code s lt ≠ .stuck) :
    ∃ values, (vs.val.map (operand entry)).mapM (Operand.read s.frame.regs) = some values ∧
      execTerm runtime code s lt = .next (s.charge runtime 1).1 (selfEntry runtime s base values) ∧
      eraseInternalEvents (s.charge runtime 1).1 = [] := by
  cases read : (vs.val.map (operand entry)).mapM (Operand.read s.frame.regs) with
  | none =>
    exfalso
    rcases selfTail_lowered callee lowered with rfl | ⟨reps, rfl⟩ <;>
      simp [execTerm, read] at nostuck
  | some values =>
    refine ⟨values, rfl, ?_, charge_erase runtime s 1⟩
    rcases selfTail_lowered callee lowered with rfl | ⟨reps, rfl⟩
    · simp only [execTerm, read]
      exact callLocal_tail runtime s base values
    · simp only [execTerm, read] at nostuck ⊢
      by_cases acc : CallRep.acceptsAll reps values = true
      · rw [if_pos acc]
        exact callLocal_tail runtime s base values
      · rw [if_neg acc] at nostuck
        exact absurd rfl nostuck

/-- The entered state keeps everything of the process but its reductions. -/
theorem selfEntry_process (runtime : Runtime World) (s : State World) (pc : Nat)
    (values : List FullVal) :
    (selfEntry runtime s pc values).process.world = s.process.world ∧
      (selfEntry runtime s pc values).process.mailbox = s.process.mailbox ∧
      (selfEntry runtime s pc values).process.heap = s.process.heap ∧
      (selfEntry runtime s pc values).process.pid = s.process.pid :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## The walk's edge -/

/-- `self_tail_entry` answers an edge only on a tail call to `f` itself, to block 0, with the
call's symbols, as many as block 0 has parameters. -/
theorem self_tail_entry_edge_inv {f : ssa.SsaFunction} {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym} {t : U32}
    {a : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.self_tail_entry f ts =
      Result.ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge t a)) :
    ts = .TailCall f.id a ∧ t = 0#u32 ∧
      ∃ blk0, f.blocks.val[0]? = some blk0 ∧ a.val.length = blk0.params.val.length := by
  cases ts
  case TailCall callee vs =>
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.self_tail_entry at h
    dsimp only at h
    split at h
    · rename_i hc
      obtain ⟨bb, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h1
      · have e := Result.ok_injective h1
        simp at e
      · obtain ⟨sb, hsb, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
        obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
        split at h2
        · rename_i hl
          have e := Result.ok_injective h2
          simp only [BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge.injEq] at e
          obtain ⟨e1, e2⟩ := e
          subst e2
          refine ⟨by rw [hc], e1.symm, _, List.getElem?_eq_getElem (by simpa using lt), ?_⟩
          have := congrArg (·.val) hl
          simpa using this
        · have e := Result.ok_injective h2
          simp at e
    · have e := Result.ok_injective h
      simp at e
  all_goals
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.self_tail_entry at h
    have e := Result.ok_injective h
    simp at e

/-- `src_term` answering `Edge` on a `TailCallDirect`: the operands symbolised by `syms`, and the
edge is `self_tail_entry`'s. -/
theorem src_term_selfTail_inv {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b : Usize}
    {arm : U32} {w w' : U64} {t : U32} {a : alloc.vec.Vec U32} {blk : ssa.SsaBlock}
    {c : ssa.FuncId} {vs : alloc.vec.Vec ssa.ValId}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w =
      Result.ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge t a, ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk) (ht : blk.term = .TailCallDirect c vs) :
    ∃ uses ops,
      BeamcCore.CertCheck.ssa.verify.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok uses ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = Result.ok (ops, ar') ∧ ar'.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.has_none ops.deref = ok false ∧ ps' = ps ∧ w' = w ∧ arm = 0#u32 ∧
      c = f.id ∧ a.val.map (·.val) = take (ops.val.map (·.val)) 0 vs.val.length ∧ t = 0#u32 ∧
      ∃ blk0, f.blocks.val[0]? = some blk0 ∧ a.val.length = blk0.params.val.length := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_term at h
  obtain ⟨sb, hsb, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  have eb : f.blocks.val[b.val] = blk := by
    rw [List.getElem?_eq_getElem lt] at hb; exact Option.some.inj hb
  obtain ⟨uses, hu, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  obtain ⟨⟨ops, ar1⟩, hs, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  cases hov : ar1.overflow
  case true => exact absurd (iteB_t hov h3) (fun e => by have e' := Result.ok_injective e; simp at e')
  have h4 := iteB_f hov h3
  obtain ⟨b1, hb1, h5⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h4
  cases hb1f : b1
  case true => exact absurd (iteB_t hb1f h5) (fun e => by have e' := Result.ok_injective e; simp at e')
  have h6 := iteB_f hb1f h5
  rw [eb] at h6 hu
  rw [ht] at h6
  obtain ⟨ts, hts, h7⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h6
  have teq := term_sym_eq hts
  cases ts with
  | TailCall c' x =>
    cases ha : (arm != 0#u32)
    case true => exact absurd (iteB_t ha h7) (fun e => by have e' := Result.ok_injective e; simp at e')
    replace h7 := iteB_f ha h7
    obtain ⟨so, hso, h8⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
    have e := Result.ok_injective h8
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    obtain ⟨e1, e2, blk0, h0, hl⟩ := self_tail_entry_edge_inv hso
    simp only [BeamcCore.CertCheck.ssa_sym.ssa.TermSym.TailCall.injEq] at e1
    obtain ⟨rfl, rfl⟩ := e1
    simp only [absTermSym, termSym, TermSym.tailCall.injEq] at teq
    rw [BeamcProofs.Ssa.deref_val] at teq
    refine ⟨uses, ops, hu, hs, hov, by rw [hb1, hb1f], rfl, rfl, by simpa using ha,
      UScalar.eq_of_val_eq teq.1.symm, teq.2, e2, blk0, h0, hl⟩
  | _ =>
    exfalso
    simp [absTermSym, termSym] at teq

/-- **`src_term_selfTail`** (SELF-TAIL-ENTRY-LEAN): the src walk's edge on a direct tail call is the
source's step into a fresh frame of `f` at block 0, whose `q`-th parameter register holds what the
symbol `a[q]` denotes; argument and parameter have the same type. -/
theorem src_term_selfTail (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : ssa.SsaFunction} {base m : Nat} {entry : List ssa.ValId} {link : Link}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Usize} {arm : U32}
    {ar ar' : ssa_sym.sym.Arena} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64}
    {t : U32} {a : alloc.vec.Vec U32} {E : Env} {s : State World} {blk : ssa.SsaBlock}
    {c : ssa.FuncId} {vs : alloc.vec.Vec ssa.ValId} {sigs : Sigs}
    (rows : RowsAt names code m f base entry link b.val)
    (hb : f.blocks.val[b.val]? = some blk) (ht : blk.term = .TailCallDirect c vs)
    (hterm : BeamcCore.CertCheck.certcheck_mach.path_check.src_term ar f px ps b arm w =
      Result.ok (BeamcCore.CertCheck.certcheck_mach.path_check.SrcOut.Edge t a, ar', ps', w'))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + blk.instrs.val.length)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, blk.instrs.val.length))
    (wf : (absArena ar).WF) (bound : (absArena ar').length < NONE)
    (uniq : UniqueDefs f) (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, blk.instrs.val.length))
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) (dsafe : DstSafe f)
    (hentry : ∀ blk0, f.blocks.val[0]? = some blk0 → entry = blk0.params.val)
    (callee : link.callee f.id = some (f, base))
    (typed : WfTyped sigs f) (sig : sigs.params f.id = some f.param_types.val) (rf : RawFlow f) :
    ∃ blk0 values, c = f.id ∧ t = 0#u32 ∧ ps' = ps ∧
      f.blocks.val[0]? = some blk0 ∧ entry = blk0.params.val ∧
      a.val.length = blk0.params.val.length ∧ vs.val.length = blk0.params.val.length ∧
      denoteAll (absArena ar') E (a.val.map (·.val)) = some values ∧
      BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s =
        .next (s.charge runtime 1).1 (selfEntry runtime s base values) ∧
      eraseInternalEvents (s.charge runtime 1).1 = [] ∧
      (selfEntry runtime s base values).currentModule = m ∧
      (selfEntry runtime s base values).frame.point.pc = blockPc f base t.val ∧
      (∀ (q : Nat) (x : U32) (p v : ssa.ValId), a.val[q]? = some x → blk0.params.val[q]? = some p →
        vs.val[q]? = some v →
        x.val < (absArena ar').length ∧
        denote (absArena ar') E x.val =
          (selfEntry runtime s base values).frame.regs (slot entry p) ∧
        ∃ ty, TyIs f v ty ∧ TyIs f p ty ∧
          (laneOf f (absArena ar') x.val).map valTypeCode = some (valTypeCode ty)) ∧
      absArena ar <+: absArena ar' ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (0, 0) := by
  obtain ⟨uses, ops, hu, hs, nov1, hn, rfl, -, -, rfl, hav, rfl, blk0, h0, hl0⟩ :=
    src_term_selfTail_inv hterm hb ht
  obtain rfl := hentry blk0 h0
  have hrt : ((∃ vs, blk.term = .Return vs) ∨ (∃ c a, blk.term = .TailCallDirect c a) ∨
      blk.term = .Unreachable) := .inr (.inl ⟨_, _, ht⟩)
  have dom := term_scoped_rt pterm reach hb hrt hu
  obtain ⟨pre, wf1, inA, ops'⟩ := syms_args hs nov1 bound hn env
    (fun u hu' => dom u (by simpa using hu')) wf rf (fun u hu' =>
      rf.term blk (List.mem_of_getElem? hb) u (by
        rw [BeamcProofs.Ssa.deref_val, term_uses_rt hrt hu, ht] at hu'; rw [ht]; exact hu'))
  have hops : uses.val = vs.val := by rw [term_uses_rt hrt hu, ht]; rfl
  rw [BeamcProofs.Ssa.deref_val, hops] at ops'
  have alanes := (syms_lanes hs nov1 bound hn (fun v j hv ne => (env.1 v j hv ne).1) env.2.2.2.1
    (fun ins d n hr => dsafe ins [] d _ (.inl (const_recipe hr [])))).2.2
  rw [BeamcProofs.Ssa.deref_val, hops] at alanes
  have olen : (ops.val.map (·.val)).length = vs.val.length := (List.Forall₂.length_eq ops').symm
  rw [take_all olen] at hav
  rw [← hav] at ops' alanes
  have vlen : vs.val.length = blk0.params.val.length := by
    rw [← olen, ← hav, List.length_map, hl0]
  -- the lowered terminator row
  obtain ⟨blk', rws, hb', hbe, hcode⟩ := rows
  rw [hb] at hb'
  cases hb'
  obtain ⟨hrl, -, back⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨row, hrow⟩ : ∃ row, rws[blk.instrs.val.length]? = some row :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have htb : termBlockExt f base blk0.params.val blk.term link
      (blockPc f base b.val + blk.instrs.val.length) = some row := by
    rcases back _ row hrow with ⟨i, hi, -⟩ | ⟨-, htb⟩
    · simp at hi
    · exact htb
  obtain ⟨lt, hlt, rfl⟩ : ∃ lt, BeamcProofs.Opt.Extracted.CoreToFullSsa.term f base
      blk0.params.val (fun _ => none) (.TailCallDirect f.id vs) link = some lt ∧
      row = .control lt := by
    rw [ht] at htb
    simp only [termBlockExt, termExt, Option.map_eq_some_iff] at htb
    obtain ⟨lt, h1, h2⟩ := htb
    exact ⟨lt, h1, h2.symm⟩
  have hat := hcode _ _ hrow
  have hstep : FullSsa.step runtime code s = execTerm runtime code s lt := by
    rw [step_at (by rw [at_.1, at_.2]; exact hat)]; rfl
  have nost := safeFrom_now safe
  rw [hstep] at nost
  obtain ⟨values, hread, hexec, er⟩ := tailCall_self_entry runtime code s callee hlt nost
  have hden : denoteAll (absArena ar') E (a.val.map (·.val)) = some values := by
    rw [← mapM_read_of_argsDenote ops', hread]
  obtain ⟨vl, vget⟩ := mapM_get (show (a.val.map (·.val)).mapM (denote (absArena ar') E) = some values
    from hden)
  -- block 0's parameters are distinct
  have nd : blk0.params.val.Nodup := by
    have sub : List.Sublist (BeamcProofs.Opt.FullPassSound.Gvn.verifierBlockDefinitions blk0)
        (f.blocks.val.flatMap BeamcProofs.Opt.FullPassSound.Gvn.verifierBlockDefinitions) := by
      unfold List.flatMap
      exact List.sublist_flatten_of_mem (List.mem_map_of_mem (List.mem_of_getElem? h0))
    have := uniq.sublist sub
    unfold BeamcProofs.Opt.FullPassSound.Gvn.verifierBlockDefinitions at this
    exact (List.nodup_append.mp this).1
  have ndv : (blk0.params.val.map (fun e : U32 => e.val)).Nodup :=
    nd.map (fun _ _ e => UScalar.eq_of_val_eq e)
  -- arguments and parameters have the callee's parameter types
  obtain ⟨⟨blk0', h0', ptys⟩, byBlock⟩ := typed
  obtain rfl : blk0 = blk0' := Option.some.inj (h0.symm.trans h0')
  have tt := (byBlock _ _ hb).2
  rw [ht] at tt
  obtain ⟨⟨tys, htys, atys⟩, -⟩ := tt
  obtain rfl : f.param_types.val = tys := Option.some.inj (sig.symm.trans htys)
  refine ⟨blk0, values, rfl, rfl, rfl, h0, rfl, hl0, vlen, hden,
    BeamcProofs.Top.resumeStep_next (by rw [hstep]; exact hexec), er, at_.1, by simp [selfEntry, blockPc],
    ?_, pre, wf1, Relation.ReflTransGen.refl⟩
  intro q x p v hx hp hv
  obtain ⟨hq, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  have hqm : q < (a.val.map (·.val)).length := by simpa using hq
  have hqv : q < values.length := by omega
  have hd := vget q hqm hqv
  simp only [List.getElem_map] at hd
  refine ⟨denote_lt hd, ?_, ?_⟩
  · rw [BeamcProofs.CertCheck.BootGlue.slot_at ndv hp, hd]
    exact (List.getElem?_eq_getElem hqv).symm
  · have hqt : q < f.param_types.val.length := by
      rw [← List.Forall₂.length_eq ptys]; exact (List.getElem?_eq_some_iff.mp hp).1
    obtain ⟨hqp, rfl⟩ := List.getElem?_eq_some_iff.mp hp
    obtain ⟨hqa, rfl⟩ := List.getElem?_eq_some_iff.mp hv
    have tv : TyIs f vs.val[q] f.param_types.val[q] := List.Forall₂.get atys hqa hqt
    have tp : TyIs f blk0.params.val[q] f.param_types.val[q] := List.Forall₂.get ptys hqp hqt
    refine ⟨_, tv, tp, ?_⟩
    have l := alanes q _ hv
    have ea : arg (a.val.map (·.val)) q = (a.val[q]).val := by
      simp [arg, List.getElem?_eq_getElem hq]
    rw [ea] at l
    rw [l, show valType f vs.val[q] = some f.param_types.val[q] from tv]
    rfl

theorem valTypeCode_inj {t u : ssa.ValType} (h : valTypeCode t = valTypeCode u) : t = u := by
  cases t <;> cases u <;> first | rfl | (simp [valTypeCode] at h)

/-- **The next path's start** at block 0's label cut. That path's walk state binds nothing and reads
values from its own environment (`boot_src`'s shape), so its environment is the entered registers
(`bootEs`). It denotes them at `(0, 0)`, is typed, and gives block 0's `q`-th parameter the value of
the edge's symbol `a[q]` in the ending path's environment `E`. Suppliers: `hlen`, `hden` and
`params` are conclusions of `src_term_selfTail`; `hnone` is the start state's shape (`resize … NONE`);
`envT` is the ending path's start contract (`CutContract`'s `EnvTyped`); `typedA` is the walk's
arena typing, kept by every row (`OkStepSrc`, `SrcLanes.typedOps_grow`). -/
theorem selfTail_start (runtime : Runtime World) {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {A ar1 : Arena} {E : Env} {s : State World}
    {a : alloc.vec.Vec U32} {values : List FullVal}
    {ps1 : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    (uniq : UniqueDefs f) (envT : EnvTyped f E) (typedA : TypedOps f A)
    (hnone : ∀ i ∈ ps1.env.val, i = BeamcCore.CertCheck.ssa_sym.sym.NONE)
    (hlen : a.val.length = entry.length)
    (hden : denoteAll A E (a.val.map (·.val)) = some values)
    (params : ∀ (q : Nat) (x : U32) (p : ssa.ValId), a.val[q]? = some x → entry[q]? = some p →
      denote A E x.val = (selfEntry runtime s base values).frame.regs (slot entry p) ∧
      ∃ ty, TyIs f p ty ∧ (laneOf f A x.val).map valTypeCode = some (valTypeCode ty))
    (hnr : ∀ v : ssa.ValId, ps1.readable.val[v.val]? = some true → ¬ RawId f v) :
    let regs := (selfEntry runtime s base values).frame.regs
    let Es := BeamcProofs.CertCheck.BootSrc.bootEs regs entry E.literal E.names E.rawMark
    EnvDenote ar1 Es f entry ps1 regs (0, 0) ∧ EnvTyped f Es ∧ Es.literal = E.literal ∧
      Es.names = E.names ∧
      ∀ (q : Nat) (x : U32) (p : ssa.ValId), a.val[q]? = some x → entry[q]? = some p →
        Es.val p.val = denote A E x.val := by
  intro regs Es
  have vl : values.length = entry.length := by
    have h := (mapM_get (show (a.val.map (·.val)).mapM (denote A E) = some values from hden)).1
    rw [h, List.length_map, hlen]
  have hty : ∀ (v : ssa.ValId) t x, f.val_types.val[v.val]? = some t →
      regs (slot entry v) = some x → LaneValue t x := by
    intro v t x ht hx
    by_cases hm : v ∈ entry
    · obtain ⟨q, hq, hv⟩ := List.getElem_of_mem hm
      have hp : entry[q]? = some v := by rw [List.getElem?_eq_getElem hq, hv]
      have hqa : q < a.val.length := by omega
      obtain ⟨hd, ty, hvt, hl⟩ := params q _ v (List.getElem?_eq_getElem hqa) hp
      obtain rfl : t = ty := Option.some.inj (ht.symm.trans hvt)
      obtain ⟨l, hl1, hl2⟩ := Option.map_eq_some_iff.mp hl
      obtain rfl := valTypeCode_inj hl2
      exact denote_laneValue envT typedA _ _ _ hl1 (hd.trans hx)
    · exfalso
      have hs : slot entry v = entry.length + v.val := by
        simp [slot, List.idxOf?_eq_none_iff.mpr hm]
      have hn : regs (slot entry v) = none := by
        rw [hs]
        exact List.getElem?_eq_none (by omega)
      rw [hn] at hx
      cases hx
  obtain ⟨h1, h2, h3, h4⟩ := BeamcProofs.CertCheck.BootSrc.boot_src (ar := ar1) (names := E.names) (mark := E.rawMark)
    hnone (CutBoot.constRegs_entry uniq _ entry regs) hty envT.2 hnr
  refine ⟨h1, h2, h3, h4, fun q x p hx hp => ?_⟩
  rw [(params q x p hx hp).1]
  exact BeamcProofs.CertCheck.BootSrc.bootEs_val p

end BeamcProofs.RouteB.Checker.SelfTail

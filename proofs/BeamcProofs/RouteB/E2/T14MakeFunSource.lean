import BeamcProofs.RouteB.E2.T14MakeFunCall
import BeamcProofs.RouteB.E2.SigsOf
import BeamcProofs.Opt.Extracted.CoreToFullSsaMakeFun
import BeamcProofs.Sim.F0.MakeFun
import BeamcProofs.Ssa.VerifyWF

/-!
# T14-MAKEFUN: the machine call returns the closure the source instruction builds

`t14_makeFun_call` gives the call's result as the closure of `f` with user arity `np - n`, `np` the
count `sigs` holds for `f`. The source's `MakeFun` names its closure by the FunT index of its function
and takes the arity from the function's signature, `param_types - captures`
(`CoreToFullSsa.instr_makeFun_funIndex`). Here the two are the same closure (B, #1967 review):

* `entry_params_verified`: a verified function's entry block has as many parameters as `param_types`
  (`verify_struct`), so `entry_params` is that count.
* `MakeFunSource`: the facts that say which source function `f` is: its row, its FunT index (unique
  in its module), and the image link `MakeFunLink` (all four fields: x-entry, module, FunT index, lambda row;
  FUNINDEX-OF-IMAGE).
* `t14_makeFun_source`: for an accepted `CallRt MakeFun`, the source instruction translates to
  `makeFun (.local m index arity)`, and the call returns `.fn (.local m index arity)` over the first
  `n` x registers, the barrier's operands.

That a real run gives such a `LineRun` is `CallRun.lineRun_of_init`; that the walk pairs this barrier with that
source instruction is `RouteB/Checker/RtOutMakeFun.lean` `makeFun_pair` (`MAKEFUN-CALL-RUN`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.E2

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv

/-- A verified function's `entry_params` is its declared parameter count. -/
theorem entry_params_verified {f : BeamcCore.Opt.ssa.SsaFunction} {m : Std.Usize}
    (ver : BeamcCore.Opt.ssa.verify.verify_code f = ok 0#u8)
    (h : certcheck_mach.path_check.entry_params f = ok m) : m.val = f.param_types.val.length := by
  obtain ⟨h0, -, hp, hpt, -⟩ := (BeamcProofs.Ssa.verify_struct f ver).1
  unfold certcheck_mach.path_check.entry_params at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i hbt
    exfalso
    have : f.blocks.val.length = 0 := by
      subst hbt
      unfold alloc.vec.Vec.is_empty at hb
      simpa using hb
    omega
  · obtain ⟨sb, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
    have e := Result.ok_injective h
    rw [← e]
    have hp' : (f.blocks.val[(0#usize : Std.Usize).val]'hl).params.val.length = f.arity.val := by
      simpa using hp
    simp only [alloc.vec.Vec.len_val]
    exact hp'.trans hpt.symm

/-- Which source function `f` is: function `id` of the source program `p`, a boxed entry `g` whose
FunT index `index` is its own in the module and whose FunT row captures `n`, linked into the image as
machine function `f` (`MakeFunLink`, read from function `caller`'s constants). -/
structure MakeFunSource (prog : Prog) (caller f : Nat) (p : BeamcCore.Opt.ssa.SsaProgram)
    (table : BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) (g : BeamcCore.Opt.ssa.SsaFunction)
    (id : BeamcCore.Opt.ssa.FuncId) (index n : Nat) : Prop where
  func : id.val = f
  row : p.functions.val[id.val]? = some g
  same : g.id = id
  key : table g.mod_atom.val id.val = some (index, n)
  unique : ∀ g' ∈ p.functions.val, g'.mod_atom.val = g.mod_atom.val →
    (table g.mod_atom.val g'.id.val).map Prod.fst = some index → g'.id.val = id.val
  boxed : g.conv = .Boxed
  link : BeamcProofs.Sim.F0.MakeFunLink prog caller f g.mod_atom.val index
    (g.param_types.val.length - n) n

variable {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (Std.U32 × Std.U32)} {atoms : Slice String}
  {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {sp sp' : Std.I64} {start : Std.Usize}
  {on_path on' : alloc.vec.Vec Std.U32} {first prev first' prev' : Std.U32}
  {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {o : mach_verify.segprod.Op}

/-- **T14-MAKEFUN**: a `CallRt MakeFun` the producer accepted as `Barrier{BAR_MAKE_FUN, [f],
xreg_words n}` returns the closure the source's `MakeFun d id free` builds, for `id` the source function
of `f` and `free` as many values as the barrier's operands: the translated instruction's closure name
`.local m index arity` is the one the return register's closure carries. No event, the world kept. -/
theorem t14_makeFun_source {W : Type} {safepoint} {t : BeamcCore.Opt.Target} {arch : Arch} {abi : Abi}
    {prog : Prog} {runtime : Runtime W} {low : List BeamcCore.Mach.lower_rt.LowFunction}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .MakeFun safepoint) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub'))
    (ri : ∃ ri, BeamcCore.CertCheck.mach.reg_info t = ok ri ∧ mach_verify.segprod.regs_of ri = ok p.ri)
    (args : arch.cArgs = BeamcProofs.CertCheck.CutArgLoc.regArgs t)
    (src : SigsOf low sigs.val) :
    ∃ (f : Std.U32) (n : Std.U64) (j : Nat), j < pos.val ∧ n.val < 2 ^ 32 ∧
      Straight mf.ops.val j pos.val ∧
      (∃ words ar1, mach_verify.segprod.xreg_words ar (UScalar.cast .U32 n) = ok (.Ok words, ar1) ∧
        ∃ ws roots imm, imm.val = [UScalar.cast .U64 f] ∧
          o = .Step (.Barrier mach_verify.linear.table.BAR_MAKE_FUN imm words roots) ws) ∧
      ∀ (sp0 : BeamcCore.Opt.ssa.SsaProgram)
        (table : BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable)
        (lf : BeamcCore.Mach.lower_rt.LowFunction) (id : BeamcCore.Opt.ssa.FuncId) (caller index : Nat)
        (fs : BeamcCore.Opt.ssa.SsaFunction) (base : Nat) (entry : List BeamcCore.Opt.ssa.ValId)
        (d : BeamcCore.Opt.ssa.ValId) (free : alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
        low[f.val]? = some lf → BeamcCore.Opt.ssa.verify.verify_code lf.ssa = ok 0#u8 →
        MakeFunSource prog caller f.val sp0 table lf.ssa id index n.val → free.val.length = n.val →
        BeamcProofs.Opt.Extracted.CoreToFullSsa.instr fs base entry (.MakeFun d id free)
            (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink sp0 (some table)) =
          some (.prim ⟨.makeFun (.local lf.ssa.mod_atom.val index (lf.ssa.param_types.val.length - n.val)),
            free.val.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry),
            [BeamcProofs.Opt.Extracted.CoreToFullSsa.slot entry d], none⟩) ∧
        ∀ (st : Nat → MState) (s s' : State W) (tr : Trace) (w₁ : W),
          LineRun mf.ops.val st j pos.val → s.m = st pos.val → s.m.env = prog.consts caller →
          RowSem.holds arch abi prog runtime .makeFun s tr w₁ s' →
          tr = [] ∧ w₁ = s.proc.world ∧ ∃ caps, caps.length = free.val.length ∧
            ArgsRepr (heapView arch prog s) ((List.range n.val).map (fun i => xWord abi s i)) caps ∧
            FullRepr (heapView arch prog s') (s'.m.regs arch.retReg)
              (.fn (.local lf.ssa.mod_atom.val index (lf.ssa.param_types.val.length - n.val)) caps) := by
  obtain ⟨f, n, np, fv, j, hj, hst, hsig, hnp, hbar, hcall⟩ :=
    t14_makeFun_call (W := W) (abi := abi) (prog := prog) (runtime := runtime) h ri args
  refine ⟨f, n, j, hj, lt_of_le_of_lt hnp np.hBounds, hst, hbar, ?_⟩
  intro sp0 table lf id caller index fs base entry d free hlf ver ms hfree
  -- the checker's count is the source function's declared parameter count
  have harity : np.val = lf.ssa.param_types.val.length := by
    obtain ⟨lf', m, hlf', hm, hmv⟩ := src _ _ _ hsig
    rw [hlf] at hlf'
    cases hlf'
    rw [← hmv]
    exact entry_params_verified ver hm
  refine ⟨BeamcProofs.Opt.Extracted.CoreToFullSsa.instr_makeFun_funIndex ms.row ms.same ms.key ms.unique
    ms.boxed (by omega) hfree, ?_⟩
  intro st s s' tr w₁ run hs henv hold
  have hx : prog.funcAt (s.m.env.syms (.XEntry f)) = some f.val := by
    rw [henv]; exact ms.link.xentry f rfl
  obtain ⟨htr, hw, index', caps, hidx, hlen, hargs, hret⟩ := hcall st s s' tr w₁ run hs hx hold
  rw [ms.link.funIndex] at hidx
  cases hidx
  rw [ms.link.modAtom, harity] at hret
  exact ⟨htr, hw, caps, hlen.trans hfree.symm, hargs, hret⟩

end BeamcProofs.RouteB.E2

import BeamcProofs.RouteB.PosScoped
import BeamcProofs.Top.CutInst

/-!
# The source side's static facts at an accepted function (`Statics`; WHOLE-STEP; LV)

`FnOwes.stat` asks, of each function of the whole program, what rule 8 needs of the source function, the lowered program
and the source valuation (`SrcSilent.SrcStatics`). Here they are read off the certified build:

* `rows`: the function's rows in `programExt`'s program (`rowsAt_of_code`);
* `uniq`, `pscope`, `pterm`, `struct`: the verifier accepted the lowered function again (`ver`), within the row
  budget of `check_func_struct` (`rows_of_accepts`, reason 60); `RouteB.PosScoped` reads the scopes off the verifier's graph, so
  functions with a `Switch` have them too;
* `dsafe`: `SsaSym.dstSafe`; `envT`, `literals`, `hnames`, `fresh`: the valuation's own hypotheses.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutStatics

open BeamcCore.Opt BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt programLink ExtCtx ExtFunctionCode blockExt blockExt_rows
  functionExt_run programExt_function_code)
open BeamcProofs.Opt.FullPassSound.Gvn (instructionCount)
open BeamcProofs.Opt.Preserve (RowsFit VerifiedFacts)
open BeamcProofs.Spec FullMachine
open BeamcProofs.SsaSym (Env EnvTyped)
open BeamcProofs.SsaSym.Ext (RowsAt)
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.CutCtxOf BeamcProofs.Top.CutInst

/-! ## The row budget -/

theorem rowsFit_of {blocks : List ssa.SsaBlock} (h : instructionCount blocks + blocks.length < 2 ^ 32) :
    RowsFit blocks := by
  have e : ∀ l : List ssa.SsaBlock,
      (l.map fun blk => blk.instrs.val.length + 1).sum = (l.map fun blk => blk.instrs.val.length).sum + l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  unfold RowsFit
  rw [e]
  exact h

/-- **An accepted function's rows fit a `u32`** (reason 60). -/
theorem rows_of_accepts {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
    {certs : Slice certfmt.Cert} {target : Target} {sigs : Slice (U32 × U32)} {g : Nat} {d : CutFnData}
    (hd : d.Accepts low target mach' certs sigs g) : RowsFit d.lf.ssa.blocks.val := by
  obtain ⟨fi, rfl, hs⟩ := hd.struct
  obtain ⟨lf, hlf, -, hn⟩ := prelude_of_struct hs
  obtain rfl : lf = d.lf := Option.some.inj (hlf.symm.trans hd.lf)
  exact rowsFit_of hn

/-- A verified function's results are slots of `val_types`. -/
theorem dest_bound {f : ssa.SsaFunction} (ver : VerifiedFacts f) (rows : RowsFit f.blocks.val) :
    ∀ blk ∈ f.blocks.val, ∀ ins ∈ blk.instrs.val,
      ∀ v ∈ BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations ins, v.val < f.val_types.val.length := by
  obtain ⟨G0, defs, run0, hcol, _, _⟩ := ver.dom
  have bounded := (BeamcProofs.Opt.FullPassSound.Gvn.collect_defs_layout
    (BeamcProofs.Opt.FullPassSound.Gvn.verifier_definition_nodes_fit run0 (BeamcProofs.Opt.Preserve.so_instr_sum_lt rows))
    hcol).2
  intro blk hb ins hi v hv
  apply bounded
  exact List.mem_flatMap.mpr ⟨blk, hb, List.mem_append_right _ (List.mem_flatMap.mpr ⟨ins, hi, hv⟩)⟩

/-- **EXC-RAW of an accepted function** (`typed_ops_ok`'s `raw_flow_ok`). -/
theorem rawFlow_of_accepts {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
    {certs : Slice certfmt.Cert} {target : Target} {sigs : Slice (U32 × U32)} {g : Nat} {d : CutFnData}
    (hd : d.Accepts low target mach' certs sigs g) (ver : VerifiedFacts d.lf.ssa) :
    BeamcProofs.SsaSym.Ext.RawFlow d.lf.ssa :=
  BeamcProofs.CertCheck.TypedOpsOk.rawFlow_of_checkMach hd.checked
    (BeamcProofs.RouteB.nodup_of_verified ver (rows_of_accepts hd)) (dest_bound ver (rows_of_accepts hd))

/-! ## The rows of the program -/

theorem forall₂_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    {a : α} (ha : a ∈ l) : ∃ b, R a b := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, hr⟩
    · exact ih ha

/-- **Every block's rows are in the program** at the function's base. -/
theorem rowsAt_of_code {program : FullSsa.Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ExtFunctionCode program f base) {b : Nat} (hb : b < f.blocks.val.length) :
    RowsAt code.names program f.mod_atom.val f base code.entry.params.val code.link b := by
  obtain ⟨output, related, -⟩ := functionExt_run code.entryRead code.lowered
  have at_ : f.blocks.val[b]? = some f.blocks.val[b] := List.getElem?_eq_getElem hb
  obtain ⟨rows, hr⟩ := forall₂_left related (a := (f.blocks.val[b], b)) (List.mem_zipIdx_iff_getElem?.mpr at_)
  have run : blockExt code.names f base code.entry.params.val code.link f.blocks.val[b] b = some rows := hr
  refine ⟨f.blocks.val[b], rows, at_, run, fun j row hj => ?_⟩
  rcases (blockExt_rows run).2.2 j row hj with ⟨i, hi, e⟩ | ⟨rfl, e⟩
  · obtain ⟨actual, read, e'⟩ := code.instruction_at at_ hi
    obtain rfl := Option.some.inj (e.symm.trans e')
    exact read
  · obtain ⟨actual, read, e'⟩ := code.terminator_at at_
    obtain rfl := Option.some.inj (e.symm.trans e')
    exact read

theorem entryOf_code {program : FullSsa.Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ExtFunctionCode program f base) : entryOf f = code.entry.params.val := by
  unfold entryOf
  rw [← List.head?_eq_getElem?, code.entryRead]
  rfl

/-! ## `Statics` -/

/-- **`FnOwes.stat`** of a verified function of the program `p` that `E.code` is the lowering of. -/
theorem statics_of {World : Type} {E : CutEnv World} {p : ssa.SsaProgram}
    {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {external : Exports} {g : Nat} {d : CutFnData}
    (built : programExt p external t = some E.code) (names : E.names = ExtCtx.ofProgram p)
    (ids : Opt.FullPassSound.Gvn.FunctionIds p) (row : p.functions.val[g]? = some d.lf.ssa)
    (ver : VerifiedFacts d.lf.ssa) (rows : RowsFit d.lf.ssa.blocks.val) (raw : BeamcProofs.SsaSym.Ext.RawFlow d.lf.ssa)
    {Es : Env} (typed : EnvTyped (cutCtxOf E p t g d).f Es)
    (literals : Es.literal = (cutCtxOf E p t g d).link.literal) (src : (cutCtxOf E p t g d).SrcNames Es) :
    Statics (cutCtxOf E p t g d) Es where
  rows b hb := by
    obtain ⟨code, hl, hn⟩ := programExt_function_code built (List.mem_of_getElem? row) (baseOf_spec ids row).2
    have h := rowsAt_of_code code hb
    rw [hn, hl, ← entryOf_code code, ← names] at h
    exact h
  uniq := BeamcProofs.RouteB.nodup_of_verified ver rows
  pscope := BeamcProofs.RouteB.PosScoped.pscoped ver rows
  pterm := BeamcProofs.RouteB.PosScoped.ptermScoped ver rows
  struct := ver.struct
  dsafe := BeamcProofs.SsaSym.Ext.dstSafe _
  raw := raw
  envT := typed
  literals := literals
  hnames := src.1
  fresh := src.2.1

end BeamcProofs.Top.CutStatics

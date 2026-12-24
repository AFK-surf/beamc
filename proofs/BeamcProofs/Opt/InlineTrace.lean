import BeamcProofs.Opt.InlineSound
import BeamcProofs.Spec.FullSsaSpec

open Aeneas Aeneas.Std

namespace BeamcProofs.Opt.Inline

open BeamcCore.Opt
open BeamcProofs.Spec

/-- The FullSsa runtime's caller-sensitive ids name the loader in the extracted optimizer's atom
table whenever they lie inside it. Ids past the table belong to atoms the program does not
mention (`FullSsa.AtomIdAgrees`); a call names only ids inside the table. -/
def LoaderAtomsAgree (atoms : Slice String) (ids : CallerSensitiveAtoms) : Prop :=
  ids.erlang < atoms.val.length → ids.loadNif < atoms.val.length →
    isErlangBif atoms ids.erlang ids.loadNif (toStr "load_nif") = true

/-- Copied resolver entries make identical requests to the full runtime oracle.
The statement is uniform in the number of inlining hops and the resolver kind. -/
theorem copied_bif_request {atoms : Slice String} {ids : CallerSensitiveAtoms}
    {site : CallSite} {source current : ssa.SsaFunction} {m f : Nat} {args : List FullVal}
    (names : LoaderAtomsAgree atoms ids) (bounded : m < atoms.val.length ∧ f < atoms.val.length)
    (copied : CopiedCall atoms site source current)
    (resolved : ResolvesBif atoms site ⟨m, f, args.length⟩) :
    BifRequest.at ids current.mod_atom.val m f args =
      BifRequest.at ids source.mod_atom.val m f args := by
  apply BifRequest.at_congr
  intro sensitive
  simp only [Spec.isCallerModSensitive, Bool.and_eq_true, beq_iff_eq] at sensitive
  have hm : m = ids.erlang := by tauto
  have hf : f = ids.loadNif := by tauto
  have arity : args.length = 2 := by tauto
  subst m f
  have names := names bounded.1 bounded.2
  have sensitiveTarget :
      (⟨ids.erlang, ids.loadNif, args.length⟩ : BifTarget).isCallerModSensitive atoms = true := by
    change isErlangBif atoms ids.erlang ids.loadNif (toStr "load_nif") = true at names
    simp [BifTarget.isCallerModSensitive, names, arity]
  exact congrArg (fun x : Std.U32 => x.val) (copied.sameModule resolved sensitiveTarget)

/-- With equal runtime operands and process state, the FullSsa BIF interface
preserves the outcome, resulting process (including world) and event. -/
theorem copied_bif_execution {atoms : Slice String} {site : CallSite}
    {source current : ssa.SsaFunction} (runtime : Runtime World) (process : Process World)
    {m f : Nat} {args : List FullVal} (names : LoaderAtomsAgree atoms runtime.atoms)
    (bounded : m < atoms.val.length ∧ f < atoms.val.length)
    (copied : CopiedCall atoms site source current)
    (resolved : ResolvesBif atoms site ⟨m, f, args.length⟩) :
    runtime.callBif process current.mod_atom.val m f args =
      runtime.callBif process source.mod_atom.val m f args := by
  have request := copied_bif_request (args := runtime.bifArgs process m f args) names bounded copied
    (by rw [Runtime.bifArgs_length]; exact resolved)
  simp only [Runtime.callBif, Runtime.bifCall, Runtime.bifStep, request]

/-- Static BIFs in FullSsa.execPrim use this primitive evaluation. Dynamic
calls use the same runtime interface after resolving an exported BIF. -/
theorem copied_bif_primitive {atoms : Slice String} {site : CallSite}
    {source current : ssa.SsaFunction} (runtime : Runtime World) (process : Process World)
    {m f : Nat} {args : List FullVal} (names : LoaderAtomsAgree atoms runtime.atoms)
    (bounded : m < atoms.val.length ∧ f < atoms.val.length)
    (copied : CopiedCall atoms site source current)
    (resolved : ResolvesBif atoms site ⟨m, f, args.length⟩) :
    (Prim.callBif m f).eval runtime current.mod_atom.val process args =
      (Prim.callBif m f).eval runtime source.mod_atom.val process args := by
  simp only [Prim.eval, copied_bif_execution runtime process names bounded copied resolved]

end BeamcProofs.Opt.Inline

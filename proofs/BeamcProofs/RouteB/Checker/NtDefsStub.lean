import BeamcProofs.RouteB.Checker.CutWhole
import BeamcProofs.RouteB.Checker.CheckFollows

/-! # Verbatim copies of `CallChecks`' and `RetSiteOf`'s definitions, to compile `NtOfCallProp` before their branch
lands. Not for merging. -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.CallChecks

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.Sim

variable {World : Type}

/-- **A runtime call that raises nothing.** -/
def Quiet : MachEv.Callee → Prop
  | .rt .Yield | .rt .GcAlloc | .rt .GrowStack | .rt .BifCmp | .rt .MakeFun | .grow => True
  | _ => False

/-- **An op of a function that raises nothing**, `NT` such functions. -/
def NtOp (P : WProg World) (NT : Nat → Prop) : beamc_core.mach.MachOp → Prop
  | .CallFunc f _ => P.tbl.thunkOf f.val = none ∧ NT f.val
  | .TailJmpFunc f => P.tbl.thunkOf f.val = none ∧ NT f.val
  | .CallInd _ _ => False
  | .TailJmpInd _ => False
  | .CallRt sym _ => Quiet (.rt sym)
  | _ => True

/-- **`NT` is closed on the machine code.** -/
def NtSet (P : WProg World) (NT : Nat → Prop) : Prop :=
  ∀ g, NT g → ∀ pc op, P.prog.opAt g pc = some op → NtOp P NT op

end BeamcProofs.RouteB.Checker.CallChecks

namespace BeamcProofs.RouteB.Checker.RetSiteOf

open BeamcCore.CertCheck

/-- **The check of the call at `q`, as the producer reads it** (T11, `p_prop`): `CmpRI cret, k` and `Jcc Eq l` after it,
`k` what the call signals an exception by and `l` the propagation block. A `CallInd`'s is its own only where it is the
last one the producer went over (`exc`). -/
structure CheckAt (p0 : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction) (q : Usize) (l : U32) :
    Prop where
  prop : mach_verify.segprod.prop_block p0 mf l = ok true
  jcc : mf.ops.val[q.val + 2]? = some (.Jcc .Eq l)
  cmp : ∃ (imm : I32) (k : U64), mf.ops.val[q.val + 1]? = some (.CmpRI p0.ri.cret imm) ∧
    (∃ i1, lift (IScalar.cast .I64 imm) = ok i1 ∧ lift (IScalar.hcast .U64 i1) = ok k) ∧
    ∀ p : mach_verify.segprod.Prod, p.ri = p0.ri →
      (∀ r n, mf.ops.val[q.val]? = some (.CallInd r n) → p.last_callind = q) →
      mach_verify.segprod.call_exc_value p mf q k = ok true

end BeamcProofs.RouteB.Checker.RetSiteOf

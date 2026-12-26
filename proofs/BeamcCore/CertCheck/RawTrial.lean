-- TRIAL: the EXC-RAW functions from R3's extraction probe, until the formal extraction.
-- [beamc_core]: function definitions
module
public import Aeneas
public import BeamcCore.CertCheck.Types
public import BeamcCore.CertCheck.FunsExternal
public import BeamcCore.CertCheck.Funs
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048

/- You can remove the following line by using the CLI option `-all-computable`: -/
noncomputable section

namespace BeamcCore.CertCheck

/-- [beamc_core::certcheck_mach::is_raw]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1099:0-1106:1 -/
def certcheck_mach.is_raw
  (raw : Slice Bool) (v : BeamcCore.Opt.ssa.ValId) : Result Bool := do
  let i ← lift (UScalar.cast .Usize v)
  let i1 := Slice.len raw
  if i < i1
  then Slice.index_usize raw i
  else ok false

/-- [beamc_core::certcheck_mach::raw_pass]: loop body 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1156:8-1163:9 -/
@[rust_loop_body]
def certcheck_mach.raw_pass_loop.body
  (v : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (ps : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
  (raw : alloc.vec.Vec Bool) (grew : Bool) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Bool) × Bool × Std.Usize) (Bool ×
    (alloc.vec.Vec Bool)))
  := do
  let i1 := alloc.vec.Vec.len ps
  if i < i1
  then
    let i2 := alloc.vec.Vec.len v
    if i < i2
    then
      let vi ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.ValId)
          ps i
      let p ← lift (UScalar.cast .Usize vi)
      let s := alloc.vec.Vec.deref raw
      let vi1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.ValId) v
          i
      let b ← certcheck_mach.is_raw s vi1
      let (raw1, grew1) ←
        if b
        then
          let i3 := alloc.vec.Vec.len raw
          if p < i3
          then
            do
            let b1 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
                raw p
            if b1
            then ok (raw, grew)
            else
              let (_, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  Bool) raw p
              let raw2 := index_mut_back true
              ok (raw2, true)
          else ok (raw, grew)
        else ok (raw, grew)
      let i3 ← i + 1#usize
      ok (cont (raw1, grew1, i3))
    else ok (done (grew, raw))
  else ok (done (grew, raw))

/-- [beamc_core::certcheck_mach::raw_pass]: loop 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1156:8-1163:9 -/
@[rust_loop]
def certcheck_mach.raw_pass_loop
  (v : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (raw : alloc.vec.Vec Bool) (grew : Bool)
  (ps : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (i : Std.Usize) :
  Result (Bool × (alloc.vec.Vec Bool))
  := do
  loop
    (fun (raw1, grew1, i1) => certcheck_mach.raw_pass_loop.body v ps raw1 grew1
      i1)
    (raw, grew, i)

/-- [beamc_core::certcheck_mach::raw_pass]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1151:0-1166:1 -/
def certcheck_mach.raw_pass
  (f : BeamcCore.Opt.ssa.SsaFunction) (e : (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId)))
  (raw : alloc.vec.Vec Bool) :
  Result (Bool × (alloc.vec.Vec Bool))
  := do
  let (i, v) := e
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 := alloc.vec.Vec.len f.blocks
  if i1 < i2
  then
    let i3 ← lift (UScalar.cast .Usize i)
    let sb ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.SsaBlock)
        f.blocks i3
    certcheck_mach.raw_pass_loop v raw false sb.params 0#usize
  else ok (false, raw)

/-- [beamc_core::certcheck_mach::term_edges]: loop body 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1140:12-1143:13 -/
@[rust_loop_body]
def certcheck_mach.term_edges_loop.body
  (cases : alloc.vec.Vec BeamcCore.Opt.ssa.SwitchCase)
  (out : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId))) (k : Std.Usize)
  :
  Result (ControlFlow ((alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId)))
    × Std.Usize) (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId))))
  := do
  let i := alloc.vec.Vec.len cases
  if k < i
  then
    let sc ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        BeamcCore.Opt.ssa.SwitchCase) cases k
    let i1 := sc.target
    let v ← alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone sc.args
    let out1 ← alloc.vec.Vec.push out (i1, v)
    let k1 ← k + 1#usize
    ok (cont (out1, k1))
  else ok (done out)

/-- [beamc_core::certcheck_mach::term_edges]: loop 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1140:12-1143:13 -/
@[rust_loop]
def certcheck_mach.term_edges_loop
  (cases : alloc.vec.Vec BeamcCore.Opt.ssa.SwitchCase)
  (out : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId))) (k : Std.Usize)
  :
  Result (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId)))
  := do
  loop
    (fun (out1, k1) => certcheck_mach.term_edges_loop.body cases out1 k1)
    (out, k)

/-- [beamc_core::certcheck_mach::term_edges]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1131:0-1148:1 -/
def certcheck_mach.term_edges
  (t : BeamcCore.Opt.ssa.SsaTerm)
  (out : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId))) :
  Result (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId)))
  := do
  match t with
  | BeamcCore.Opt.ssa.SsaTerm.Return _ => ok out
  | BeamcCore.Opt.ssa.SsaTerm.Jump target args =>
    let v ← alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone args
    alloc.vec.Vec.push out (target, v)
  | BeamcCore.Opt.ssa.SsaTerm.Branch _ then_bb then_args else_bb else_args =>
    let v ← alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone then_args
    let out1 ← alloc.vec.Vec.push out (then_bb, v)
    let v1 ←
      alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone else_args
    alloc.vec.Vec.push out1 (else_bb, v1)
  | BeamcCore.Opt.ssa.SsaTerm.TailCallDirect _ _ => ok out
  | BeamcCore.Opt.ssa.SsaTerm.Raise _ _ => ok out
  | BeamcCore.Opt.ssa.SsaTerm.Unreachable => ok out
  | BeamcCore.Opt.ssa.SsaTerm.Switch _ _ cases default default_args =>
    let out1 ← certcheck_mach.term_edges_loop cases out 0#usize
    let v ←
      alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone default_args
    alloc.vec.Vec.push out1 (default, v)
  | BeamcCore.Opt.ssa.SsaTerm.TailCallApply _ _ _ => ok out
  | BeamcCore.Opt.ssa.SsaTerm.TailCallFun _ _ => ok out
  | BeamcCore.Opt.ssa.SsaTerm.TailCallBif _ _ _ => ok out

/-- [beamc_core::certcheck_mach::arg_edges]: loop body 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1124:4-1127:5 -/
@[rust_loop_body]
def certcheck_mach.arg_edges_loop.body
  (f : BeamcCore.Opt.ssa.SsaFunction)
  (out : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId))) (b : Std.Usize)
  :
  Result (ControlFlow ((alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId)))
    × Std.Usize) (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId))))
  := do
  let i := alloc.vec.Vec.len f.blocks
  if b < i
  then
    let sb ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.SsaBlock)
        f.blocks b
    let out1 ← certcheck_mach.term_edges sb.term out
    let b1 ← b + 1#usize
    ok (cont (out1, b1))
  else ok (done out)

/-- [beamc_core::certcheck_mach::arg_edges]: loop 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1124:4-1127:5 -/
@[rust_loop]
def certcheck_mach.arg_edges_loop
  (f : BeamcCore.Opt.ssa.SsaFunction)
  (out : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId))) (b : Std.Usize)
  :
  Result (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId)))
  := do
  loop
    (fun (out1, b1) => certcheck_mach.arg_edges_loop.body f out1 b1)
    (out, b)

/-- [beamc_core::certcheck_mach::arg_edges]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1121:0-1129:1 -/
@[reducible]
def certcheck_mach.arg_edges
  (f : BeamcCore.Opt.ssa.SsaFunction) :
  Result (alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId)))
  := do
  certcheck_mach.arg_edges_loop f (alloc.vec.Vec.new (Std.U32 × (alloc.vec.Vec
    BeamcCore.Opt.ssa.ValId))) 0#usize


/-- [beamc_core::certcheck_mach::raw_def]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1117:0-1123:1 -/
def certcheck_mach.raw_def
  (ins : BeamcCore.Opt.ssa.SsaInstr) (raw : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  match ins with
  | BeamcCore.Opt.ssa.SsaInstr.ConstSmall _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.ConstAtom _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.ConstNil _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.ConstFloatBits _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.BoxI64 _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.UnboxI64 _ _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.Add _ _ _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.Sub _ _ _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.Mul _ _ _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.IntDiv _ _ _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.IntRem _ _ _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.CmpEq _ _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.CmpLt _ _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.MakeTuple _ _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.TupleGet _ _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.MakeCons _ _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.ConsHead _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.ConsTail _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.CallDirect _ _ _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.CallBif _ _ _ _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.CallApply _ _ _ _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.Send _ _ _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.RecvPeek _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.RecvWait _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.RecvRemove => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.RedsCheck _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.HeapCheck _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.Line _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.ConstLiteral _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.MakeFun _ _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.CallFun _ _ _ _ => ok raw
  | BeamcCore.Opt.ssa.SsaInstr.Prim dsts po _ _ =>
    match po with
    | BeamcCore.Opt.ssa.PrimOp.TypeTest _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.IsFunctionArity => ok raw
    | BeamcCore.Opt.ssa.PrimOp.TestArity _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.IsTaggedTuple _ _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.IsNativeRecord _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.IsRecordAccessible _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.Cmp _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.HasMapFields => ok raw
    | BeamcCore.Opt.ssa.PrimOp.TupleSetElement _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.UpdateRecord _ _ _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.MapGetElements => ok raw
    | BeamcCore.Opt.ssa.PrimOp.MapPutAssoc => ok raw
    | BeamcCore.Opt.ssa.PrimOp.MapPutExact => ok raw
    | BeamcCore.Opt.ssa.PrimOp.PutRecord _ _ _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.GetRecordElements _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.GetRecordField _ _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.GetException =>
      let i := alloc.vec.Vec.len dsts
      if i > 2#usize
      then
        let vi ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.ValId)
            dsts 2#usize
        let i1 ← lift (UScalar.cast .Usize vi)
        let i2 := alloc.vec.Vec.len raw
        if i1 < i2
        then
          let i3 ← lift (UScalar.cast .Usize vi)
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              Bool) raw i3
          ok (index_mut_back true)
        else ok raw
      else ok raw
    | BeamcCore.Opt.ssa.PrimOp.CatchValue => ok raw
    | BeamcCore.Opt.ssa.PrimOp.BuildStacktrace => ok raw
    | BeamcCore.Opt.ssa.PrimOp.RawRaise => ok raw
    | BeamcCore.Opt.ssa.PrimOp.ReRaise => ok raw
    | BeamcCore.Opt.ssa.PrimOp.Raise _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.FloatFromTerm => ok raw
    | BeamcCore.Opt.ssa.PrimOp.FloatUnbox => ok raw
    | BeamcCore.Opt.ssa.PrimOp.FloatBox => ok raw
    | BeamcCore.Opt.ssa.PrimOp.FloatArith _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.FloatArithUnchecked _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.FloatCmp _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.FloatTrunc _ _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.IntBitOp _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.Bif _ _ _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.CheckTimeout => ok raw
    | BeamcCore.Opt.ssa.PrimOp.RecvNext => ok raw
    | BeamcCore.Opt.ssa.PrimOp.RecvTimeout => ok raw
    | BeamcCore.Opt.ssa.PrimOp.RecvMarkerReserve => ok raw
    | BeamcCore.Opt.ssa.PrimOp.RecvMarkerBind => ok raw
    | BeamcCore.Opt.ssa.PrimOp.RecvMarkerUse => ok raw
    | BeamcCore.Opt.ssa.PrimOp.RecvMarkerClear => ok raw
    | BeamcCore.Opt.ssa.PrimOp.BsStartMatch => ok raw
    | BeamcCore.Opt.ssa.PrimOp.BsGetPosition => ok raw
    | BeamcCore.Opt.ssa.PrimOp.BsSetPosition => ok raw
    | BeamcCore.Opt.ssa.PrimOp.BsGetTail => ok raw
    | BeamcCore.Opt.ssa.PrimOp.BsTestTail _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.BsTestUnit _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.BsEnsureAtLeast _ _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.BsEnsureExactly _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.BsMatchString _ _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.BsEqual _ _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.BsGet _ _ _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.BsSkip _ _ _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.BsInitWritable => ok raw
    | BeamcCore.Opt.ssa.PrimOp.BsCreateBin _ _ => ok raw
    | BeamcCore.Opt.ssa.PrimOp.NifStart => ok raw

/-- [beamc_core::certcheck_mach::raw_defs]: loop body 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1110:4-1113:5 -/
@[rust_loop_body]
def certcheck_mach.raw_defs_loop.body
  (instrs : Slice BeamcCore.Opt.ssa.SsaInstr) (raw : alloc.vec.Vec Bool) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Bool) × Std.Usize) (alloc.vec.Vec Bool))
  := do
  let i1 := Slice.len instrs
  if i < i1
  then
    let si ← Slice.index_usize instrs i
    let raw1 ← certcheck_mach.raw_def si raw
    let i2 ← i + 1#usize
    ok (cont (raw1, i2))
  else ok (done raw)

/-- [beamc_core::certcheck_mach::raw_defs]: loop 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1110:4-1113:5 -/
@[rust_loop]
def certcheck_mach.raw_defs_loop
  (instrs : Slice BeamcCore.Opt.ssa.SsaInstr) (raw : alloc.vec.Vec Bool) (i : Std.Usize) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (raw1, i1) => certcheck_mach.raw_defs_loop.body instrs raw1 i1)
    (raw, i)

/-- [beamc_core::certcheck_mach::raw_defs]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1108:0-1114:1 -/
@[reducible]
def certcheck_mach.raw_defs
  (instrs : Slice BeamcCore.Opt.ssa.SsaInstr) (raw : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  certcheck_mach.raw_defs_loop instrs raw 0#usize

/-- [beamc_core::certcheck_mach::any_true]: loop body 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1090:4-1095:5 -/
@[rust_loop_body]
def certcheck_mach.any_true_loop.body
  (xs : Slice Bool) (any : Bool) (i : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize) Bool)
  := do
  let i1 := Slice.len xs
  if i < i1
  then
    let b ← Slice.index_usize xs i
    let any1 ← if b
                 then ok true
                 else ok any
    let i2 ← i + 1#usize
    ok (cont (any1, i2))
  else ok (done any)

/-- [beamc_core::certcheck_mach::any_true]: loop 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1090:4-1095:5 -/
@[rust_loop]
def certcheck_mach.any_true_loop
  (xs : Slice Bool) (any : Bool) (i : Std.Usize) : Result Bool := do
  loop
    (fun (any1, i1) => certcheck_mach.any_true_loop.body xs any1 i1)
    (any, i)

/-- [beamc_core::certcheck_mach::any_true]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1087:0-1097:1 -/
@[reducible]
def certcheck_mach.any_true (xs : Slice Bool) : Result Bool := do
  certcheck_mach.any_true_loop xs false 0#usize

/-- [beamc_core::certcheck_mach::raw_vals]: loop body 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1064:4-1067:5 -/
@[rust_loop_body]
def certcheck_mach.raw_vals_loop0.body
  (v : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock) (raw : alloc.vec.Vec Bool) (b : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Bool) × Std.Usize) (alloc.vec.Vec Bool))
  := do
  let i := alloc.vec.Vec.len v
  if b < i
  then
    let sb ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.SsaBlock)
        v b
    let s := alloc.vec.Vec.deref sb.instrs
    let raw1 ← certcheck_mach.raw_defs s raw
    let b1 ← b + 1#usize
    ok (cont (raw1, b1))
  else ok (done raw)

/-- [beamc_core::certcheck_mach::raw_vals]: loop 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1064:4-1067:5 -/
@[rust_loop]
def certcheck_mach.raw_vals_loop0
  (v : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock) (raw : alloc.vec.Vec Bool) (b : Std.Usize) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (raw1, b1) => certcheck_mach.raw_vals_loop0.body v raw1 b1)
    (raw, b)

/-- [beamc_core::certcheck_mach::raw_vals]: loop body 2:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1077:8-1082:9 -/
@[rust_loop_body]
def certcheck_mach.raw_vals_loop1_loop0.body
  (fi : BeamcCore.Opt.ssa.FuncId) (i : Std.U32) (i1 : Std.U32) (i2 : Std.U16)
  (cc : BeamcCore.Opt.ssa.CallConv) (v : alloc.vec.Vec BeamcCore.Opt.ssa.ValType)
  (v1 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType) (v2 : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock)
  (v3 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType)
  (edges : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId)))
  (raw : alloc.vec.Vec Bool) (grew : Bool) (e : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Bool) × Bool × Std.Usize)
    ((alloc.vec.Vec Bool) × Bool))
  := do
  let i3 := alloc.vec.Vec.len edges
  if e < i3
  then
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        (alloc.vec.Vec BeamcCore.Opt.ssa.ValId))) edges e
    let (b, raw1) ←
      certcheck_mach.raw_pass
        {
          id := fi,
          mod_atom := i,
          fun_atom := i1,
          arity := i2,
          conv := cc,
          param_types := v,
          ret_types := v1,
          blocks := v2,
          val_types := v3
        } p raw
    let grew1 ← if b
                  then ok true
                  else ok grew
    let e1 ← e + 1#usize
    ok (cont (raw1, grew1, e1))
  else ok (done (raw, grew))

/-- [beamc_core::certcheck_mach::raw_vals]: loop 2:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1077:8-1082:9 -/
@[rust_loop]
def certcheck_mach.raw_vals_loop1_loop0
  (fi : BeamcCore.Opt.ssa.FuncId) (i : Std.U32) (i1 : Std.U32) (i2 : Std.U16)
  (cc : BeamcCore.Opt.ssa.CallConv) (v : alloc.vec.Vec BeamcCore.Opt.ssa.ValType)
  (v1 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType) (v2 : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock)
  (v3 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType) (raw : alloc.vec.Vec Bool)
  (edges : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId))) (grew : Bool)
  (e : Std.Usize) :
  Result ((alloc.vec.Vec Bool) × Bool)
  := do
  loop
    (fun (raw1, grew1, e1) => certcheck_mach.raw_vals_loop1_loop0.body fi i i1
      i2 cc v v1 v2 v3 edges raw1 grew1 e1)
    (raw, grew, e)

/-- [beamc_core::certcheck_mach::raw_vals]: loop body 1:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1074:4-1083:5 -/
@[rust_loop_body]
def certcheck_mach.raw_vals_loop1.body
  (fi : BeamcCore.Opt.ssa.FuncId) (i : Std.U32) (i1 : Std.U32) (i2 : Std.U16)
  (cc : BeamcCore.Opt.ssa.CallConv) (v : alloc.vec.Vec BeamcCore.Opt.ssa.ValType)
  (v1 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType) (v2 : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock)
  (v3 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType)
  (edges : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId)))
  (raw : alloc.vec.Vec Bool) (grew : Bool) :
  Result (ControlFlow ((alloc.vec.Vec Bool) × Bool) (alloc.vec.Vec Bool))
  := do
  if grew
  then
    let (raw1, grew1) ←
      certcheck_mach.raw_vals_loop1_loop0 fi i i1 i2 cc v v1 v2 v3 raw edges
        false 0#usize
    ok (cont (raw1, grew1))
  else ok (done raw)

/-- [beamc_core::certcheck_mach::raw_vals]: loop 1:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1074:4-1083:5 -/
@[rust_loop]
def certcheck_mach.raw_vals_loop1
  (fi : BeamcCore.Opt.ssa.FuncId) (i : Std.U32) (i1 : Std.U32) (i2 : Std.U16)
  (cc : BeamcCore.Opt.ssa.CallConv) (v : alloc.vec.Vec BeamcCore.Opt.ssa.ValType)
  (v1 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType) (v2 : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock)
  (v3 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType) (raw : alloc.vec.Vec Bool)
  (edges : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId))) (grew : Bool)
  :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (raw1, grew1) => certcheck_mach.raw_vals_loop1.body fi i i1 i2 cc v v1
      v2 v3 edges raw1 grew1)
    (raw, grew)

/-- [beamc_core::certcheck_mach::raw_vals]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1060:0-1085:1 -/
def certcheck_mach.raw_vals
  (f : BeamcCore.Opt.ssa.SsaFunction) : Result (alloc.vec.Vec Bool) := do
  let i := alloc.vec.Vec.len f.val_types
  let raw ←
    alloc.vec.Vec.resize core.clone.CloneBool (alloc.vec.Vec.new Bool) i false
  let raw1 ← certcheck_mach.raw_vals_loop0 f.blocks raw 0#usize
  let s := alloc.vec.Vec.deref raw1
  let b ← certcheck_mach.any_true s
  if b
  then
    let edges ← certcheck_mach.arg_edges f
    certcheck_mach.raw_vals_loop1 f.id f.mod_atom f.fun_atom f.arity 
      f.conv f.param_types f.ret_types f.blocks f.val_types raw1 edges true
  else ok raw1

/-- [beamc_core::certcheck_mach::raw_edge_ok]: loop body 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1174:8-1177:9 -/
@[rust_loop_body]
def certcheck_mach.raw_edge_ok_loop.body
  (v : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (raw : Slice Bool)
  (ps : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (ok1 : Bool) (i : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize) Bool)
  := do
  let i1 := alloc.vec.Vec.len ps
  if i < i1
  then
    if ok1
    then
      let vi ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.ValId)
          ps i
      let b ← certcheck_mach.is_raw raw vi
      let vi1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.ValId) v
          i
      let b1 ← certcheck_mach.is_raw raw vi1
      let i2 ← i + 1#usize
      ok (cont (b = b1, i2))
    else ok (done ok1)
  else ok (done ok1)

/-- [beamc_core::certcheck_mach::raw_edge_ok]: loop 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1174:8-1177:9 -/
@[rust_loop]
def certcheck_mach.raw_edge_ok_loop
  (v : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (raw : Slice Bool)
  (ps : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (ok1 : Bool) (i : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (ok2, i1) => certcheck_mach.raw_edge_ok_loop.body v raw ps ok2 i1)
    (ok1, i)

/-- [beamc_core::certcheck_mach::raw_edge_ok]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1169:0-1182:1 -/
def certcheck_mach.raw_edge_ok
  (f : BeamcCore.Opt.ssa.SsaFunction) (e : (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId)))
  (raw : Slice Bool) :
  Result Bool
  := do
  let (i, v) := e
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 := alloc.vec.Vec.len f.blocks
  if i1 < i2
  then
    let i3 ← lift (UScalar.cast .Usize i)
    let sb ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.SsaBlock)
        f.blocks i3
    let i4 := alloc.vec.Vec.len sb.params
    let i5 := alloc.vec.Vec.len v
    certcheck_mach.raw_edge_ok_loop v raw sb.params (i4 = i5) 0#usize
  else ok false

/-- [beamc_core::certcheck_mach::none_raw]: loop body 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1187:4-1192:5 -/
@[rust_loop_body]
def certcheck_mach.none_raw_loop.body
  (vs : Slice BeamcCore.Opt.ssa.ValId) (raw : Slice Bool) (ok1 : Bool) (i : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize) Bool)
  := do
  let i1 := Slice.len vs
  if i < i1
  then
    let vi ← Slice.index_usize vs i
    let b ← certcheck_mach.is_raw raw vi
    let ok2 ← if b
                then ok false
                else ok ok1
    let i2 ← i + 1#usize
    ok (cont (ok2, i2))
  else ok (done ok1)

/-- [beamc_core::certcheck_mach::none_raw]: loop 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1187:4-1192:5 -/
@[rust_loop]
def certcheck_mach.none_raw_loop
  (vs : Slice BeamcCore.Opt.ssa.ValId) (raw : Slice Bool) (ok1 : Bool) (i : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (ok2, i1) => certcheck_mach.none_raw_loop.body vs raw ok2 i1)
    (ok1, i)

/-- [beamc_core::certcheck_mach::none_raw]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1184:0-1194:1 -/
@[reducible]
def certcheck_mach.none_raw
  (vs : Slice BeamcCore.Opt.ssa.ValId) («from» : Std.Usize) (raw : Slice Bool) :
  Result Bool
  := do
  certcheck_mach.none_raw_loop vs raw true «from»

/-- [beamc_core::certcheck_mach::raw_instr_ok]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1198:0-1213:1 -/
def certcheck_mach.raw_instr_ok
  (ins : BeamcCore.Opt.ssa.SsaInstr) (raw : Slice Bool) : Result Bool := do
  match ins with
  | BeamcCore.Opt.ssa.SsaInstr.ConstSmall _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.ConstAtom _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.ConstNil _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.ConstFloatBits _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.BoxI64 _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.UnboxI64 _ _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.Add _ _ _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.Sub _ _ _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.Mul _ _ _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.IntDiv _ _ _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.IntRem _ _ _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.CmpEq _ _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.CmpLt _ _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.MakeTuple _ _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.TupleGet _ _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.MakeCons _ _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.ConsHead _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.ConsTail _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.CallDirect _ _ _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.CallBif _ _ _ _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.CallApply _ _ _ _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.Send _ _ _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.RecvPeek _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.RecvWait _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.RecvRemove =>
    let us ←
      ssa.verify.instr_uses BeamcCore.Opt.ssa.SsaInstr.RecvRemove (alloc.vec.Vec.new
        BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.RedsCheck _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.HeapCheck _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.Line _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.ConstLiteral _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.MakeFun _ _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.CallFun _ _ _ _ =>
    let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaInstr.Prim _ po args _ =>
    match po with
    | BeamcCore.Opt.ssa.PrimOp.TypeTest _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.IsFunctionArity =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.TestArity _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.IsTaggedTuple _ _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.IsNativeRecord _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.IsRecordAccessible _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.Cmp _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.HasMapFields =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.TupleSetElement _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.UpdateRecord _ _ _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.MapGetElements =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.MapPutAssoc =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.MapPutExact =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.PutRecord _ _ _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.GetRecordElements _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.GetRecordField _ _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.GetException =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.CatchValue =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.BuildStacktrace =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.RawRaise =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.ReRaise =>
      let i := alloc.vec.Vec.len args
      if i = 2#usize
      then
        let vi ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.ValId)
            args 0#usize
        let b ← certcheck_mach.is_raw raw vi
        if b
        then
          let s := alloc.vec.Vec.deref args
          certcheck_mach.none_raw s 1#usize raw
        else ok false
      else ok false
    | BeamcCore.Opt.ssa.PrimOp.Raise _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.FloatFromTerm =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.FloatUnbox =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.FloatBox =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.FloatArith _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.FloatArithUnchecked _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.FloatCmp _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.FloatTrunc _ _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.IntBitOp _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.Bif _ _ _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.CheckTimeout =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.RecvNext =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.RecvTimeout =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.RecvMarkerReserve =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.RecvMarkerBind =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.RecvMarkerUse =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.RecvMarkerClear =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.BsStartMatch =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.BsGetPosition =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.BsSetPosition =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.BsGetTail =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.BsTestTail _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.BsTestUnit _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.BsEnsureAtLeast _ _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.BsEnsureExactly _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.BsMatchString _ _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.BsEqual _ _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.BsGet _ _ _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.BsSkip _ _ _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.BsInitWritable =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.BsCreateBin _ _ =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw
    | BeamcCore.Opt.ssa.PrimOp.NifStart =>
      let us ← ssa.verify.instr_uses ins (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
      let s := alloc.vec.Vec.deref us
      certcheck_mach.none_raw s 0#usize raw

/-- [beamc_core::certcheck_mach::raw_term_ok]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1216:0-1227:1 -/
def certcheck_mach.raw_term_ok
  (t : BeamcCore.Opt.ssa.SsaTerm) (raw : Slice Bool) : Result Bool := do
  match t with
  | BeamcCore.Opt.ssa.SsaTerm.Return _ =>
    let us ← ssa.verify.term_uses t (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaTerm.Jump _ _ => ok true
  | BeamcCore.Opt.ssa.SsaTerm.Branch cond _ _ _ _ =>
    let b ← certcheck_mach.is_raw raw cond
    ok (¬ b)
  | BeamcCore.Opt.ssa.SsaTerm.TailCallDirect _ _ =>
    let us ← ssa.verify.term_uses t (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaTerm.Raise _ _ =>
    let us ← ssa.verify.term_uses t (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaTerm.Unreachable =>
    let us ←
      ssa.verify.term_uses BeamcCore.Opt.ssa.SsaTerm.Unreachable (alloc.vec.Vec.new
        BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaTerm.Switch val _ _ _ _ =>
    let b ← certcheck_mach.is_raw raw val
    ok (¬ b)
  | BeamcCore.Opt.ssa.SsaTerm.TailCallApply _ _ _ =>
    let us ← ssa.verify.term_uses t (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaTerm.TailCallFun _ _ =>
    let us ← ssa.verify.term_uses t (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw
  | BeamcCore.Opt.ssa.SsaTerm.TailCallBif _ _ _ =>
    let us ← ssa.verify.term_uses t (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId)
    let s := alloc.vec.Vec.deref us
    certcheck_mach.none_raw s 0#usize raw

/-- [beamc_core::certcheck_mach::raw_exit_ok]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1231:0-1243:1 -/
def certcheck_mach.raw_exit_ok
  (f : BeamcCore.Opt.ssa.SsaFunction) (ins : BeamcCore.Opt.ssa.SsaInstr) (raw : Slice Bool) :
  Result Bool
  := do
  let o ← ssa.verify.instr_edge ins
  match o with
  | none => ok true
  | some h =>
    let t ← lift (UScalar.cast .Usize h)
    let i := alloc.vec.Vec.len f.blocks
    if t < i
    then
      let sb ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          BeamcCore.Opt.ssa.SsaBlock) f.blocks t
      let s := alloc.vec.Vec.deref sb.params
      certcheck_mach.none_raw s 0#usize raw
    else ok false

/-- [beamc_core::certcheck_mach::raw_block_ok]: loop body 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1248:4-1253:5 -/
@[rust_loop_body]
def certcheck_mach.raw_block_ok_loop.body
  (f : BeamcCore.Opt.ssa.SsaFunction) (v : alloc.vec.Vec BeamcCore.Opt.ssa.SsaInstr) (raw : Slice Bool)
  (ok1 : Bool) (i : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize) Bool)
  := do
  let i1 := alloc.vec.Vec.len v
  if i < i1
  then
    let si ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.SsaInstr)
        v i
    let b ← certcheck_mach.raw_instr_ok si raw
    let ok2 ←
      if b
      then
        do
        let b1 ← certcheck_mach.raw_exit_ok f si raw
        if b1
        then ok ok1
        else ok false
      else ok false
    let i2 ← i + 1#usize
    ok (cont (ok2, i2))
  else ok (done ok1)

/-- [beamc_core::certcheck_mach::raw_block_ok]: loop 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1248:4-1253:5 -/
@[rust_loop]
def certcheck_mach.raw_block_ok_loop
  (f : BeamcCore.Opt.ssa.SsaFunction) (v : alloc.vec.Vec BeamcCore.Opt.ssa.SsaInstr) (raw : Slice Bool)
  (ok1 : Bool) (i : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (ok2, i1) => certcheck_mach.raw_block_ok_loop.body f v raw ok2 i1)
    (ok1, i)

/-- [beamc_core::certcheck_mach::raw_block_ok]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1245:0-1255:1 -/
def certcheck_mach.raw_block_ok
  (f : BeamcCore.Opt.ssa.SsaFunction) (b : BeamcCore.Opt.ssa.SsaBlock) (raw : Slice Bool) :
  Result Bool
  := do
  let ok1 ← certcheck_mach.raw_term_ok b.term raw
  certcheck_mach.raw_block_ok_loop f b.instrs raw ok1 0#usize

/-- [beamc_core::certcheck_mach::raw_flow_ok]: loop body 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1267:4-1272:5 -/
@[rust_loop_body]
def certcheck_mach.raw_flow_ok_loop0.body
  (fi : BeamcCore.Opt.ssa.FuncId) (i : Std.U32) (i1 : Std.U32) (i2 : Std.U16)
  (cc : BeamcCore.Opt.ssa.CallConv) (v : alloc.vec.Vec BeamcCore.Opt.ssa.ValType)
  (v1 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType) (v2 : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock)
  (v3 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType) (raw : Slice Bool) (ok1 : Bool)
  (b : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize) Bool)
  := do
  let i3 := alloc.vec.Vec.len v2
  if b < i3
  then
    let sb ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.Opt.ssa.SsaBlock)
        v2 b
    let b1 ←
      certcheck_mach.raw_block_ok
        {
          id := fi,
          mod_atom := i,
          fun_atom := i1,
          arity := i2,
          conv := cc,
          param_types := v,
          ret_types := v1,
          blocks := v2,
          val_types := v3
        } sb raw
    let ok2 ← if b1
                then ok ok1
                else ok false
    let b2 ← b + 1#usize
    ok (cont (ok2, b2))
  else ok (done ok1)

/-- [beamc_core::certcheck_mach::raw_flow_ok]: loop 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1267:4-1272:5 -/
@[rust_loop]
def certcheck_mach.raw_flow_ok_loop0
  (fi : BeamcCore.Opt.ssa.FuncId) (i : Std.U32) (i1 : Std.U32) (i2 : Std.U16)
  (cc : BeamcCore.Opt.ssa.CallConv) (v : alloc.vec.Vec BeamcCore.Opt.ssa.ValType)
  (v1 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType) (v2 : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock)
  (v3 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType) (raw : Slice Bool) (ok1 : Bool)
  (b : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (ok2, b1) => certcheck_mach.raw_flow_ok_loop0.body fi i i1 i2 cc v v1
      v2 v3 raw ok2 b1)
    (ok1, b)

/-- [beamc_core::certcheck_mach::raw_flow_ok]: loop body 1:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1275:4-1280:5 -/
@[rust_loop_body]
def certcheck_mach.raw_flow_ok_loop1.body
  (fi : BeamcCore.Opt.ssa.FuncId) (i : Std.U32) (i1 : Std.U32) (i2 : Std.U16)
  (cc : BeamcCore.Opt.ssa.CallConv) (v : alloc.vec.Vec BeamcCore.Opt.ssa.ValType)
  (v1 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType) (v2 : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock)
  (v3 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType) (raw : Slice Bool)
  (edges : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId))) (ok1 : Bool)
  (e : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize) Bool)
  := do
  let i3 := alloc.vec.Vec.len edges
  if e < i3
  then
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        (alloc.vec.Vec BeamcCore.Opt.ssa.ValId))) edges e
    let b ←
      certcheck_mach.raw_edge_ok
        {
          id := fi,
          mod_atom := i,
          fun_atom := i1,
          arity := i2,
          conv := cc,
          param_types := v,
          ret_types := v1,
          blocks := v2,
          val_types := v3
        } p raw
    let ok2 ← if b
                then ok ok1
                else ok false
    let e1 ← e + 1#usize
    ok (cont (ok2, e1))
  else ok (done ok1)

/-- [beamc_core::certcheck_mach::raw_flow_ok]: loop 1:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1275:4-1280:5 -/
@[rust_loop]
def certcheck_mach.raw_flow_ok_loop1
  (fi : BeamcCore.Opt.ssa.FuncId) (i : Std.U32) (i1 : Std.U32) (i2 : Std.U16)
  (cc : BeamcCore.Opt.ssa.CallConv) (v : alloc.vec.Vec BeamcCore.Opt.ssa.ValType)
  (v1 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType) (v2 : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock)
  (v3 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType) (raw : Slice Bool) (ok1 : Bool)
  (edges : alloc.vec.Vec (Std.U32 × (alloc.vec.Vec BeamcCore.Opt.ssa.ValId)))
  (e : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (ok2, e1) => certcheck_mach.raw_flow_ok_loop1.body fi i i1 i2 cc v v1
      v2 v3 raw edges ok2 e1)
    (ok1, e)

/-- [beamc_core::certcheck_mach::raw_flow_ok]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1261:0-1282:1 -/
def certcheck_mach.raw_flow_ok
  (f : BeamcCore.Opt.ssa.SsaFunction) (raw : Slice Bool) : Result Bool := do
  let b ← alloc.vec.Vec.is_empty f.blocks
  let ok1 ←
    if b
    then ok true
    else
      do
      let sb ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          BeamcCore.Opt.ssa.SsaBlock) f.blocks 0#usize
      let s := alloc.vec.Vec.deref sb.params
      certcheck_mach.none_raw s 0#usize raw
  let b1 ← certcheck_mach.path_check.handler_at f 0#usize
  let ok2 ← if b1
              then ok false
              else ok ok1
  let ok3 ←
    certcheck_mach.raw_flow_ok_loop0 f.id f.mod_atom f.fun_atom f.arity 
      f.conv f.param_types f.ret_types f.blocks f.val_types raw ok2 0#usize
  let edges ← certcheck_mach.arg_edges f
  certcheck_mach.raw_flow_ok_loop1 f.id f.mod_atom f.fun_atom f.arity 
    f.conv f.param_types f.ret_types f.blocks f.val_types raw ok3 edges 0#usize

end BeamcCore.CertCheck

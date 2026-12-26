import BeamcCore.CertCheck.Funs

/-!
# Rule 8: `src_row`'s per-instruction tail

The extracted `src_row` repeats one continuation for every `SsaInstr` constructor (Rust's
`if let CallBif` / `if let Send` split the match). `srcTail` is that continuation, copied verbatim
from the `ConstSmall` arm (`Funs.lean`) with the instruction left free; every arm other than
`CallBif` (a `has_key` check, then this tail) and `Send` (its effect arm also binds the message)
is `srcTail` up to the name of its result-binding loop.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

namespace BeamcCore.CertCheck

/-- `src_row` after `syms` / `has_none`, for instruction `ins` with argument symbols `args`. -/
def certcheck_mach.path_check.srcTail
  (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena) (f : BeamcCore.Opt.ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt)
  (ps : certcheck_mach.path_check.P) (ins : BeamcCore.Opt.ssa.SsaInstr) (args : alloc.vec.Vec Std.U32)
  (takes : Bool) (work : Std.U64) :
  Result (certcheck_mach.path_check.RowOut × BeamcCore.Opt.ssa_sym.sym.Arena ×
    certcheck_mach.path_check.P × Std.U64)
  := do
  let b2 ← certcheck_mach.path_check.handler_edge_unrelated f ins
  if b2
  then
    ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_UNDEF, ar1, ps,
      work)
  else
    let s2 := alloc.vec.Vec.deref args
    let (s3, ar2) ← certcheck_mach.path_check.instr_sym ar1 f ins s2
    if ar2.overflow
    then
      ok (certcheck_mach.path_check.RowOut.Bad opt_verify.REJECT_SIZE,
        ar2, ps, work)
    else
      let k1 ← certcheck_mach.path_check.arith_kind ps px ins s3
      match k1 with
      | BeamcCore.Opt.ssa_sym.ssa.Kind.Pure =>
        if takes
        then
          ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_UNDEF,
            ar2, ps, work)
        else
          let i := alloc.vec.Vec.len s3.defs
          if i != 1#usize
          then
            ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_UNDEF,
              ar2, ps, work)
          else
            let (vi, i1) ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (BeamcCore.Opt.ssa.ValId × Std.U32)) s3.defs 0#usize
            if i1 = ssa_sym.sym.NONE
            then
              ok (certcheck_mach.path_check.RowOut.Bad
                certcheck.CC_UNDEF, ar2, ps, work)
            else
              let i2 ← lift (UScalar.cast .Usize vi)
              let (_, index_mut_back) ←
                alloc.vec.Vec.index_mut
                  (core.slice.index.SliceIndexUsizeSlice Std.U32)
                  ps.env i2
              let v := index_mut_back i1
              ok (certcheck_mach.path_check.RowOut.Next, ar2,
                { ps with env := v }, work)
      | BeamcCore.Opt.ssa_sym.ssa.Kind.Fallible =>
        let i := alloc.vec.Vec.len s3.defs
        if i != 1#usize
        then
          ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_UNDEF,
            ar2, ps, work)
        else
          if s3.fails = ssa_sym.sym.NONE
          then
            ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_UNDEF,
              ar2, ps, work)
          else
            let (o, ps1) ← certcheck_mach.path_check.next_dec ps px
            match o with
            | none =>
              ok (certcheck_mach.path_check.RowOut.Bad
                certcheck.CC_DECIDE, ar2, ps1, work)
            | some d =>
              let (justified, ar3, work1) ←
                certcheck_mach.path_check.justifies ar2 ps1 px d
                  s3.fails takes work
              if ar3.overflow
              then
                ok (certcheck_mach.path_check.RowOut.Bad
                  opt_verify.REJECT_SIZE, ar3, ps1, work1)
              else
                if justified
                then
                  let v ←
                    alloc.vec.Vec.push ps1.decided (s3.fails, takes)
                  if takes
                  then
                    match s3.exit with
                    | none =>
                      ok (certcheck_mach.path_check.RowOut.Bad
                        certcheck.CC_END, ar3, { ps1 with decided := v },
                        work1)
                    | some t =>
                      ok (certcheck_mach.path_check.RowOut.Left t
                        (alloc.vec.Vec.new Std.U32), ar3,
                        { ps1 with decided := v }, work1)
                  else
                    let (vi, i1) ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice (BeamcCore.Opt.ssa.ValId
                        × Std.U32)) s3.defs 0#usize
                    let i2 ← lift (UScalar.cast .Usize vi)
                    let (_, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice Std.U32)
                        ps1.env i2
                    let v1 := index_mut_back i1
                    ok (certcheck_mach.path_check.RowOut.Next, ar3,
                      { ps1 with env := v1, decided := v }, work1)
                else
                  ok (certcheck_mach.path_check.RowOut.Bad
                    certcheck.CC_DECIDE, ar3, ps1, work1)
      | BeamcCore.Opt.ssa_sym.ssa.Kind.Raising =>
        let handler ← certcheck_mach.path_check.exit_block s3.exit
        let b3 ←
          certcheck_mach.path_check.takes_without_edge takes handler
        if b3
        then
          ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_END, ar2,
            ps, work)
        else
          let o ← certcheck_mach.path_check.barrier_key ins
          match o with
          | none =>
            ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_UNDEF,
              ar2, ps, work)
          | some x =>
            let (paired, ar3, ps1, work1) ←
              certcheck_mach.path_check.pair_barrier ar2 f px ps x work
            if ar3.overflow
            then
              ok (certcheck_mach.path_check.RowOut.Bad
                opt_verify.REJECT_SIZE, ar3, ps1, work1)
            else
              match paired with
              | none =>
                ok (certcheck_mach.path_check.RowOut.Bad
                  certcheck.CC_SYNC, ar3, ps1, work1)
              | some r =>
                let i := alloc.vec.Vec.len s3.defs
                let i1 := alloc.vec.Vec.len r
                if i != i1
                then
                  ok (certcheck_mach.path_check.RowOut.Bad
                    certcheck.CC_SYNC, ar3, ps1, work1)
                else
                  let s4 := alloc.vec.Vec.deref s3.defs
                  let s5 := alloc.vec.Vec.deref r
                  let b3 ←
                    certcheck_mach.path_check.results_named ar3 s4 s5 takes
                  if b3
                  then
                    let s6 := alloc.vec.Vec.deref r
                    let (ex, ar4, ps2, work2) ←
                      certcheck_mach.path_check.exc_decide ar3 ps1 px s6
                        handler takes work1
                    if ex = certcheck_mach.path_check.EXC_RAISED
                    then
                      let s7 := alloc.vec.Vec.deref s3.defs
                      let ps3 ← certcheck_mach.path_check.clear_defs ps2 s7
                      ok (certcheck_mach.path_check.RowOut.Left handler
                        (alloc.vec.Vec.new Std.U32), ar4, ps3, work2)
                    else
                      if ex != opt_verify.VALID
                      then
                        ok (certcheck_mach.path_check.RowOut.Bad ex, ar4,
                          ps2, work2)
                      else
                        let ps3 ←
                          certcheck_mach.path_check.src_row_loop0 ps2
                            s3.defs r 0#usize
                        ok (certcheck_mach.path_check.RowOut.Next, ar4,
                          ps3, work2)
                  else
                    ok (certcheck_mach.path_check.RowOut.Bad
                      certcheck.CC_SYNC, ar3, ps1, work1)
      | BeamcCore.Opt.ssa_sym.ssa.Kind.Effect =>
        let handler ← certcheck_mach.path_check.exit_block s3.exit
        let b3 ←
          certcheck_mach.path_check.takes_without_edge takes handler
        if b3
        then
          ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_END, ar2,
            ps, work)
        else
          let o ← certcheck_mach.path_check.barrier_key ins
          match o with
          | none =>
            ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_UNDEF,
              ar2, ps, work)
          | some x =>
            let (paired, ar3, ps1, work1) ←
              certcheck_mach.path_check.pair_barrier ar2 f px ps x work
            if ar3.overflow
            then
              ok (certcheck_mach.path_check.RowOut.Bad
                opt_verify.REJECT_SIZE, ar3, ps1, work1)
            else
              match paired with
              | none =>
                ok (certcheck_mach.path_check.RowOut.Bad
                  certcheck.CC_SYNC, ar3, ps1, work1)
              | some r =>
                let i := alloc.vec.Vec.len s3.defs
                let i1 := alloc.vec.Vec.len r
                if i != i1
                then
                  ok (certcheck_mach.path_check.RowOut.Bad
                    certcheck.CC_SYNC, ar3, ps1, work1)
                else
                  let s4 := alloc.vec.Vec.deref s3.defs
                  let s5 := alloc.vec.Vec.deref r
                  let b3 ←
                    certcheck_mach.path_check.results_named ar3 s4 s5 takes
                  if b3
                  then
                    let s6 := alloc.vec.Vec.deref r
                    let (ex, ar4, ps2, work2) ←
                      certcheck_mach.path_check.exc_decide ar3 ps1 px s6
                        handler takes work1
                    if ex = certcheck_mach.path_check.EXC_RAISED
                    then
                      let s7 := alloc.vec.Vec.deref s3.defs
                      let ps3 ← certcheck_mach.path_check.clear_defs ps2 s7
                      ok (certcheck_mach.path_check.RowOut.Left handler
                        (alloc.vec.Vec.new Std.U32), ar4, ps3, work2)
                    else
                      if ex != opt_verify.VALID
                      then
                        ok (certcheck_mach.path_check.RowOut.Bad ex, ar4,
                          ps2, work2)
                      else
                        let ps3 ←
                          certcheck_mach.path_check.src_row_loop1 ps2
                            s3.defs r 0#usize
                        ok (certcheck_mach.path_check.RowOut.Next, ar4,
                          ps3, work2)
                  else
                    ok (certcheck_mach.path_check.RowOut.Bad
                      certcheck.CC_SYNC, ar3, ps1, work1)
      | BeamcCore.Opt.ssa_sym.ssa.Kind.Marker =>
        if takes
        then
          ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_FORMAT,
            ar2, ps, work)
        else ok (certcheck_mach.path_check.RowOut.Next, ar2, ps, work)
      | BeamcCore.Opt.ssa_sym.ssa.Kind.Unsupported =>
        ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_UNDEF, ar2,
          ps, work)

/-- The `Send dst _ msg _` arm of `src_row` after `syms` / `has_none` (its effect arm binds the
message's own symbol). -/
def certcheck_mach.path_check.srcTailSend
  (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena) (f : BeamcCore.Opt.ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt)
  (ps : certcheck_mach.path_check.P) (ins : BeamcCore.Opt.ssa.SsaInstr) (dst msg : BeamcCore.Opt.ssa.ValId)
  (args : alloc.vec.Vec Std.U32) (takes : Bool) (work : Std.U64) :
  Result (certcheck_mach.path_check.RowOut × BeamcCore.Opt.ssa_sym.sym.Arena ×
    certcheck_mach.path_check.P × Std.U64)
  := do
  let b2 ← certcheck_mach.path_check.handler_edge_unrelated f ins
  if b2
  then
    ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_UNDEF, ar1, ps,
      work)
  else
    let s2 := alloc.vec.Vec.deref args
    let (s3, ar2) ← certcheck_mach.path_check.instr_sym ar1 f ins s2
    if ar2.overflow
    then
      ok (certcheck_mach.path_check.RowOut.Bad opt_verify.REJECT_SIZE,
        ar2, ps, work)
    else
      let k1 ← certcheck_mach.path_check.arith_kind ps px ins s3
      match k1 with
      | BeamcCore.Opt.ssa_sym.ssa.Kind.Pure =>
        if takes
        then
          ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_UNDEF,
            ar2, ps, work)
        else
          let i := alloc.vec.Vec.len s3.defs
          if i != 1#usize
          then
            ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_UNDEF,
              ar2, ps, work)
          else
            let (vi, i1) ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                (BeamcCore.Opt.ssa.ValId × Std.U32)) s3.defs 0#usize
            if i1 = ssa_sym.sym.NONE
            then
              ok (certcheck_mach.path_check.RowOut.Bad
                certcheck.CC_UNDEF, ar2, ps, work)
            else
              let i2 ← lift (UScalar.cast .Usize vi)
              let (_, index_mut_back) ←
                alloc.vec.Vec.index_mut
                  (core.slice.index.SliceIndexUsizeSlice Std.U32)
                  ps.env i2
              let v := index_mut_back i1
              ok (certcheck_mach.path_check.RowOut.Next, ar2,
                { ps with env := v }, work)
      | BeamcCore.Opt.ssa_sym.ssa.Kind.Fallible =>
        let i := alloc.vec.Vec.len s3.defs
        if i != 1#usize
        then
          ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_UNDEF,
            ar2, ps, work)
        else
          if s3.fails = ssa_sym.sym.NONE
          then
            ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_UNDEF,
              ar2, ps, work)
          else
            let (o, ps1) ← certcheck_mach.path_check.next_dec ps px
            match o with
            | none =>
              ok (certcheck_mach.path_check.RowOut.Bad
                certcheck.CC_DECIDE, ar2, ps1, work)
            | some d =>
              let (justified, ar3, work1) ←
                certcheck_mach.path_check.justifies ar2 ps1 px d
                  s3.fails takes work
              if ar3.overflow
              then
                ok (certcheck_mach.path_check.RowOut.Bad
                  opt_verify.REJECT_SIZE, ar3, ps1, work1)
              else
                if justified
                then
                  let v ←
                    alloc.vec.Vec.push ps1.decided (s3.fails, takes)
                  if takes
                  then
                    match s3.exit with
                    | none =>
                      ok (certcheck_mach.path_check.RowOut.Bad
                        certcheck.CC_END, ar3, { ps1 with decided := v },
                        work1)
                    | some t =>
                      ok (certcheck_mach.path_check.RowOut.Left t
                        (alloc.vec.Vec.new Std.U32), ar3,
                        { ps1 with decided := v }, work1)
                  else
                    let (vi, i1) ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice (BeamcCore.Opt.ssa.ValId
                        × Std.U32)) s3.defs 0#usize
                    let i2 ← lift (UScalar.cast .Usize vi)
                    let (_, index_mut_back) ←
                      alloc.vec.Vec.index_mut
                        (core.slice.index.SliceIndexUsizeSlice Std.U32)
                        ps1.env i2
                    let v1 := index_mut_back i1
                    ok (certcheck_mach.path_check.RowOut.Next, ar3,
                      { ps1 with env := v1, decided := v }, work1)
                else
                  ok (certcheck_mach.path_check.RowOut.Bad
                    certcheck.CC_DECIDE, ar3, ps1, work1)
      | BeamcCore.Opt.ssa_sym.ssa.Kind.Raising =>
        let handler ← certcheck_mach.path_check.exit_block s3.exit
        let b3 ←
          certcheck_mach.path_check.takes_without_edge takes handler
        if b3
        then
          ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_END, ar2,
            ps, work)
        else
          let o ← certcheck_mach.path_check.barrier_key ins
          match o with
          | none =>
            ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_UNDEF,
              ar2, ps, work)
          | some x =>
            let (paired, ar3, ps1, work1) ←
              certcheck_mach.path_check.pair_barrier ar2 f px ps x work
            if ar3.overflow
            then
              ok (certcheck_mach.path_check.RowOut.Bad
                opt_verify.REJECT_SIZE, ar3, ps1, work1)
            else
              match paired with
              | none =>
                ok (certcheck_mach.path_check.RowOut.Bad
                  certcheck.CC_SYNC, ar3, ps1, work1)
              | some r =>
                let i := alloc.vec.Vec.len s3.defs
                let i1 := alloc.vec.Vec.len r
                if i != i1
                then
                  ok (certcheck_mach.path_check.RowOut.Bad
                    certcheck.CC_SYNC, ar3, ps1, work1)
                else
                  let (v, ar4) ←
                    certcheck_mach.path_check.src_val ar3 f ps1 msg
                  if ar4.overflow
                  then
                    ok (certcheck_mach.path_check.RowOut.Bad
                      opt_verify.REJECT_SIZE, ar4, ps1, work1)
                  else
                    if v = ssa_sym.sym.NONE
                    then
                      ok (certcheck_mach.path_check.RowOut.Bad
                        certcheck.CC_UNLISTED, ar4, ps1, work1)
                    else
                      let b3 ←
                        certcheck_mach.path_check.same_val_type f dst msg
                      if b3
                      then
                        let i2 ← lift (UScalar.cast .Usize dst)
                        let (_, index_mut_back) ←
                          alloc.vec.Vec.index_mut
                            (core.slice.index.SliceIndexUsizeSlice Std.U32)
                            ps1.env i2
                        let v1 := index_mut_back v
                        ok (certcheck_mach.path_check.RowOut.Next, ar4,
                          { ps1 with env := v1 }, work1)
                      else
                        ok (certcheck_mach.path_check.RowOut.Bad
                          certcheck.CC_SYNC, ar4, ps1, work1)
      | BeamcCore.Opt.ssa_sym.ssa.Kind.Effect =>
        let handler ← certcheck_mach.path_check.exit_block s3.exit
        let b3 ←
          certcheck_mach.path_check.takes_without_edge takes handler
        if b3
        then
          ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_END, ar2,
            ps, work)
        else
          let o ← certcheck_mach.path_check.barrier_key ins
          match o with
          | none =>
            ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_UNDEF,
              ar2, ps, work)
          | some x =>
            let (paired, ar3, ps1, work1) ←
              certcheck_mach.path_check.pair_barrier ar2 f px ps x work
            if ar3.overflow
            then
              ok (certcheck_mach.path_check.RowOut.Bad
                opt_verify.REJECT_SIZE, ar3, ps1, work1)
            else
              match paired with
              | none =>
                ok (certcheck_mach.path_check.RowOut.Bad
                  certcheck.CC_SYNC, ar3, ps1, work1)
              | some r =>
                let i := alloc.vec.Vec.len s3.defs
                let i1 := alloc.vec.Vec.len r
                if i != i1
                then
                  ok (certcheck_mach.path_check.RowOut.Bad
                    certcheck.CC_SYNC, ar3, ps1, work1)
                else
                  let (v, ar4) ←
                    certcheck_mach.path_check.src_val ar3 f ps1 msg
                  if ar4.overflow
                  then
                    ok (certcheck_mach.path_check.RowOut.Bad
                      opt_verify.REJECT_SIZE, ar4, ps1, work1)
                  else
                    if v = ssa_sym.sym.NONE
                    then
                      ok (certcheck_mach.path_check.RowOut.Bad
                        certcheck.CC_UNLISTED, ar4, ps1, work1)
                    else
                      let b3 ←
                        certcheck_mach.path_check.same_val_type f dst msg
                      if b3
                      then
                        let i2 ← lift (UScalar.cast .Usize dst)
                        let (_, index_mut_back) ←
                          alloc.vec.Vec.index_mut
                            (core.slice.index.SliceIndexUsizeSlice Std.U32)
                            ps1.env i2
                        let v1 := index_mut_back v
                        ok (certcheck_mach.path_check.RowOut.Next, ar4,
                          { ps1 with env := v1 }, work1)
                      else
                        ok (certcheck_mach.path_check.RowOut.Bad
                          certcheck.CC_SYNC, ar4, ps1, work1)
      | BeamcCore.Opt.ssa_sym.ssa.Kind.Marker =>
        if takes
        then
          ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_FORMAT,
            ar2, ps, work)
        else ok (certcheck_mach.path_check.RowOut.Next, ar2, ps, work)
      | BeamcCore.Opt.ssa_sym.ssa.Kind.Unsupported =>
        ok (certcheck_mach.path_check.RowOut.Bad certcheck.CC_UNDEF, ar2,
          ps, work)

/-- The `Goto cond edges` arm of `src_term` (every terminator arm repeats it), after `syms` /
`has_none` / `term_sym`; with BRANCH-JOIN (#1820) it reads the function `f` and the block `b`. -/
def certcheck_mach.path_check.srcGoto
  (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena) (f : BeamcCore.Opt.ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt)
  (ps : certcheck_mach.path_check.P) (b : Std.Usize)
  (cond : Std.U32) (edges : alloc.vec.Vec (BeamcCore.Opt.ssa.BlockId × (alloc.vec.Vec Std.U32)))
  (arm : Std.U32) (work : Std.U64) :
  Result (certcheck_mach.path_check.SrcOut × BeamcCore.Opt.ssa_sym.sym.Arena ×
    certcheck_mach.path_check.P × Std.U64)
  := do
    let i ← lift (UScalar.cast .Usize arm)
    let i1 := alloc.vec.Vec.len edges
    if i >= i1
    then
      ok (certcheck_mach.path_check.SrcOut.Bad certcheck.CC_FORMAT, ar1,
        ps, work)
    else
      if cond != ssa_sym.sym.NONE
      then
        let i2 := alloc.vec.Vec.len edges
        if i2 != 2#usize
        then
          ok (certcheck_mach.path_check.SrcOut.Bad certcheck.CC_UNDEF,
            ar1, ps, work)
        else
          let (o, ps1) ← certcheck_mach.path_check.next_dec ps px
          match o with
          | none =>
            ok (certcheck_mach.path_check.SrcOut.Bad certcheck.CC_DECIDE,
              ar1, ps1, work)
          | some d =>
            let (justified, ar2, work1) ←
              certcheck_mach.path_check.justifies ar1 ps1 px d cond (arm
                = 0#u32) work
            if ar2.overflow
            then
              ok (certcheck_mach.path_check.SrcOut.Bad
                opt_verify.REJECT_SIZE, ar2, ps1, work1)
            else
              let s3 := alloc.vec.Vec.deref edges
              let (joined, ar3, ps2, work2) ←
                certcheck_mach.path_check.branch_join_step ar2 f px ps1 d
                  b s3 arm justified work1
              if ar3.overflow
              then
                ok (certcheck_mach.path_check.SrcOut.Bad
                  opt_verify.REJECT_SIZE, ar3, ps2, work2)
              else
                if justified
                then
                  let ps3 ←
                    if justified
                    then
                      do
                      let v ←
                        alloc.vec.Vec.push ps2.decided (cond, arm =
                          0#u32)
                      ok { ps2 with decided := v }
                    else ok ps2
                  let i3 ← lift (UScalar.cast .Usize arm)
                  let (tb, a) ←
                    alloc.vec.Vec.index
                      (core.slice.index.SliceIndexUsizeSlice (BeamcCore.Opt.ssa.BlockId
                      × (alloc.vec.Vec Std.U32))) edges i3
                  let v ←
                    alloc.vec.CloneVec.clone core.clone.CloneU32 a
                  ok (certcheck_mach.path_check.SrcOut.Edge tb v, ar3,
                    ps3, work2)
                else
                  if joined
                  then
                    let ps3 ←
                      if justified
                      then
                        do
                        let v ←
                          alloc.vec.Vec.push ps2.decided (cond, arm =
                            0#u32)
                        ok { ps2 with decided := v }
                      else ok ps2
                    let i3 ← lift (UScalar.cast .Usize arm)
                    let (tb, a) ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice
                        (BeamcCore.Opt.ssa.BlockId × (alloc.vec.Vec Std.U32))) edges
                        i3
                    let v ←
                      alloc.vec.CloneVec.clone core.clone.CloneU32 a
                    ok (certcheck_mach.path_check.SrcOut.Edge tb v, ar3,
                      ps3, work2)
                  else
                    ok (certcheck_mach.path_check.SrcOut.Bad
                      certcheck.CC_DECIDE, ar3, ps2, work2)
      else
        let i2 ← lift (UScalar.cast .Usize arm)
        let (tb, a) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (BeamcCore.Opt.ssa.BlockId × (alloc.vec.Vec Std.U32))) edges i2
        let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 a
        ok (certcheck_mach.path_check.SrcOut.Edge tb v, ar1, ps, work)

end BeamcCore.CertCheck

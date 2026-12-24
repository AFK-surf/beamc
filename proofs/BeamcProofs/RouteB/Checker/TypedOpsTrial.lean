import BeamcCore.CertCheck.Funs

/-! Trial only: `typed_ops_ok` as the extraction probe of `6d86a4f8` gives it, until the re-extraction has it. -/

open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

noncomputable section

namespace BeamcCore.CertCheck

/-- [beamc_core::certcheck_mach::LANE_NONE]
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 946:0-946:24 -/
@[global_simps, irreducible] def certcheck_mach.LANE_NONE : Std.U8 := 0#u8

/-- [beamc_core::certcheck_mach::LANE_TERM]
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 947:0-947:24 -/
@[global_simps, irreducible] def certcheck_mach.LANE_TERM : Std.U8 := 1#u8

/-- [beamc_core::certcheck_mach::LANE_I64]
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 948:0-948:23 -/
@[global_simps, irreducible] def certcheck_mach.LANE_I64 : Std.U8 := 2#u8

/-- [beamc_core::certcheck_mach::LANE_F64]
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 949:0-949:23 -/
@[global_simps, irreducible] def certcheck_mach.LANE_F64 : Std.U8 := 3#u8

/-- [beamc_core::certcheck_mach::LANE_BOOL]
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 950:0-950:24 -/
@[global_simps, irreducible] def certcheck_mach.LANE_BOOL : Std.U8 := 4#u8

/-- [beamc_core::certcheck_mach::LANE_RAW]
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 951:0-951:23 -/
@[global_simps, irreducible] def certcheck_mach.LANE_RAW : Std.U8 := 5#u8

/-- [beamc_core::certcheck_mach::type_lane]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 953:0-961:1 -/
def certcheck_mach.type_lane (t : BeamcCore.Opt.ssa.ValType) : Result Std.U8 := do
  match t with
  | BeamcCore.Opt.ssa.ValType.Term => ok certcheck_mach.LANE_TERM
  | BeamcCore.Opt.ssa.ValType.I64 => ok certcheck_mach.LANE_I64
  | BeamcCore.Opt.ssa.ValType.F64 => ok certcheck_mach.LANE_F64
  | BeamcCore.Opt.ssa.ValType.Bool => ok certcheck_mach.LANE_BOOL
  | BeamcCore.Opt.ssa.ValType.RawHeapPtr => ok certcheck_mach.LANE_RAW

/-- [beamc_core::certcheck_mach::op_lanes]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 965:0-1007:1 -/
def certcheck_mach.op_lanes
  (o : Std.U16) : Result (Option (Std.U8 × Std.U8 × Std.U8)) := do
  if o >= ssa_sym.ssa.OP_TYPE_TEST
  then
    if o < ssa_sym.ssa.OP_CMP
    then
      ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_NONE,
        certcheck_mach.LANE_BOOL))
    else
      if o >= ssa_sym.ssa.OP_CMP
      then
        if o < 300#u16
        then
          ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
            certcheck_mach.LANE_BOOL))
        else
          if o = ssa_sym.ssa.OP_ADD_TERM
          then
            ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
              certcheck_mach.LANE_TERM))
          else
            if o = ssa_sym.ssa.OP_SUB_TERM
            then
              ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
                certcheck_mach.LANE_TERM))
            else
              if o = ssa_sym.ssa.OP_MUL_TERM
              then
                ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
                  certcheck_mach.LANE_TERM))
              else
                if o = ssa_sym.ssa.OP_TUPLE_GET
                then
                  ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
                    certcheck_mach.LANE_TERM))
                else
                  if o = ssa_sym.ssa.OP_MAKE_TUPLE
                  then
                    ok (some (certcheck_mach.LANE_TERM,
                      certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM))
                  else
                    if o = ssa_sym.ssa.OP_MAKE_CONS
                    then
                      ok (some (certcheck_mach.LANE_TERM,
                        certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM))
                    else
                      if o = ssa_sym.ssa.OP_LIST
                      then
                        ok (some (certcheck_mach.LANE_TERM,
                          certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM))
                      else
                        if o = ssa_sym.ssa.OP_ADD_I64
                        then
                          ok (some (certcheck_mach.LANE_I64,
                            certcheck_mach.LANE_I64, certcheck_mach.LANE_I64))
                        else
                          if o = ssa_sym.ssa.OP_SUB_I64
                          then
                            ok (some (certcheck_mach.LANE_I64,
                              certcheck_mach.LANE_I64,
                              certcheck_mach.LANE_I64))
                          else
                            if o = ssa_sym.ssa.OP_MUL_I64
                            then
                              ok (some (certcheck_mach.LANE_I64,
                                certcheck_mach.LANE_I64,
                                certcheck_mach.LANE_I64))
                            else
                              if o = ssa_sym.ssa.OP_ADD_I64_WRAP
                              then
                                ok (some (certcheck_mach.LANE_I64,
                                  certcheck_mach.LANE_I64,
                                  certcheck_mach.LANE_I64))
                              else
                                if o = ssa_sym.ssa.OP_SUB_I64_WRAP
                                then
                                  ok (some (certcheck_mach.LANE_I64,
                                    certcheck_mach.LANE_I64,
                                    certcheck_mach.LANE_I64))
                                else
                                  if o = ssa_sym.ssa.OP_MUL_I64_WRAP
                                  then
                                    ok (some (certcheck_mach.LANE_I64,
                                      certcheck_mach.LANE_I64,
                                      certcheck_mach.LANE_I64))
                                  else
                                    if o = ssa_sym.ssa.OP_EQ_I64
                                    then
                                      ok (some (certcheck_mach.LANE_I64,
                                        certcheck_mach.LANE_I64,
                                        certcheck_mach.LANE_BOOL))
                                    else
                                      if o = ssa_sym.ssa.OP_LT_I64
                                      then
                                        ok (some (certcheck_mach.LANE_I64,
                                          certcheck_mach.LANE_I64,
                                          certcheck_mach.LANE_BOOL))
                                      else
                                        if o = ssa_sym.ssa.OP_CONS_HEAD
                                        then
                                          ok (some (certcheck_mach.LANE_TERM,
                                            certcheck_mach.LANE_NONE,
                                            certcheck_mach.LANE_TERM))
                                        else
                                          if o = ssa_sym.ssa.OP_CONS_TAIL
                                          then
                                            ok (some (certcheck_mach.LANE_TERM,
                                              certcheck_mach.LANE_NONE,
                                              certcheck_mach.LANE_TERM))
                                          else
                                            if o = ssa_sym.ssa.OP_TEST_ARITY
                                            then
                                              ok (some
                                                (certcheck_mach.LANE_TERM,
                                                certcheck_mach.LANE_TERM,
                                                certcheck_mach.LANE_BOOL))
                                            else
                                              if o =
                                                ssa_sym.ssa.OP_IS_TAGGED_TUPLE
                                              then
                                                ok (some
                                                  (certcheck_mach.LANE_TERM,
                                                  certcheck_mach.LANE_TERM,
                                                  certcheck_mach.LANE_BOOL))
                                              else
                                                if o = ssa_sym.ssa.OP_BOX_I64
                                                then
                                                  ok (some
                                                    (certcheck_mach.LANE_I64,
                                                    certcheck_mach.LANE_NONE,
                                                    certcheck_mach.LANE_TERM))
                                                else
                                                  if o =
                                                    ssa_sym.ssa.OP_UNBOX_I64
                                                  then
                                                    ok (some
                                                      (certcheck_mach.LANE_TERM,
                                                      certcheck_mach.LANE_NONE,
                                                      certcheck_mach.LANE_I64))
                                                  else
                                                    if o =
                                                      ssa_sym.ssa.OP_FLOAT_BOX
                                                    then
                                                      ok (some
                                                        (certcheck_mach.LANE_F64,
                                                        certcheck_mach.LANE_NONE,
                                                        certcheck_mach.LANE_TERM))
                                                    else
                                                      if o =
                                                        ssa_sym.ssa.OP_FLOAT_UNBOX
                                                      then
                                                        ok (some
                                                          (certcheck_mach.LANE_TERM,
                                                          certcheck_mach.LANE_NONE,
                                                          certcheck_mach.LANE_F64))
                                                      else
                                                        if o =
                                                          ssa_sym.ssa.OP_BOX_BOOL
                                                        then
                                                          ok (some
                                                            (certcheck_mach.LANE_BOOL,
                                                            certcheck_mach.LANE_NONE,
                                                            certcheck_mach.LANE_TERM))
                                                        else ok none
      else
        if o = ssa_sym.ssa.OP_ADD_TERM
        then
          ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
            certcheck_mach.LANE_TERM))
        else
          if o = ssa_sym.ssa.OP_SUB_TERM
          then
            ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
              certcheck_mach.LANE_TERM))
          else
            if o = ssa_sym.ssa.OP_MUL_TERM
            then
              ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
                certcheck_mach.LANE_TERM))
            else
              if o = ssa_sym.ssa.OP_TUPLE_GET
              then
                ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
                  certcheck_mach.LANE_TERM))
              else
                if o = ssa_sym.ssa.OP_MAKE_TUPLE
                then
                  ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
                    certcheck_mach.LANE_TERM))
                else
                  if o = ssa_sym.ssa.OP_MAKE_CONS
                  then
                    ok (some (certcheck_mach.LANE_TERM,
                      certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM))
                  else
                    if o = ssa_sym.ssa.OP_LIST
                    then
                      ok (some (certcheck_mach.LANE_TERM,
                        certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM))
                    else
                      if o = ssa_sym.ssa.OP_ADD_I64
                      then
                        ok (some (certcheck_mach.LANE_I64,
                          certcheck_mach.LANE_I64, certcheck_mach.LANE_I64))
                      else
                        if o = ssa_sym.ssa.OP_SUB_I64
                        then
                          ok (some (certcheck_mach.LANE_I64,
                            certcheck_mach.LANE_I64, certcheck_mach.LANE_I64))
                        else
                          if o = ssa_sym.ssa.OP_MUL_I64
                          then
                            ok (some (certcheck_mach.LANE_I64,
                              certcheck_mach.LANE_I64,
                              certcheck_mach.LANE_I64))
                          else
                            if o = ssa_sym.ssa.OP_ADD_I64_WRAP
                            then
                              ok (some (certcheck_mach.LANE_I64,
                                certcheck_mach.LANE_I64,
                                certcheck_mach.LANE_I64))
                            else
                              if o = ssa_sym.ssa.OP_SUB_I64_WRAP
                              then
                                ok (some (certcheck_mach.LANE_I64,
                                  certcheck_mach.LANE_I64,
                                  certcheck_mach.LANE_I64))
                              else
                                if o = ssa_sym.ssa.OP_MUL_I64_WRAP
                                then
                                  ok (some (certcheck_mach.LANE_I64,
                                    certcheck_mach.LANE_I64,
                                    certcheck_mach.LANE_I64))
                                else
                                  if o = ssa_sym.ssa.OP_EQ_I64
                                  then
                                    ok (some (certcheck_mach.LANE_I64,
                                      certcheck_mach.LANE_I64,
                                      certcheck_mach.LANE_BOOL))
                                  else
                                    if o = ssa_sym.ssa.OP_LT_I64
                                    then
                                      ok (some (certcheck_mach.LANE_I64,
                                        certcheck_mach.LANE_I64,
                                        certcheck_mach.LANE_BOOL))
                                    else
                                      if o = ssa_sym.ssa.OP_CONS_HEAD
                                      then
                                        ok (some (certcheck_mach.LANE_TERM,
                                          certcheck_mach.LANE_NONE,
                                          certcheck_mach.LANE_TERM))
                                      else
                                        if o = ssa_sym.ssa.OP_CONS_TAIL
                                        then
                                          ok (some (certcheck_mach.LANE_TERM,
                                            certcheck_mach.LANE_NONE,
                                            certcheck_mach.LANE_TERM))
                                        else
                                          if o = ssa_sym.ssa.OP_TEST_ARITY
                                          then
                                            ok (some (certcheck_mach.LANE_TERM,
                                              certcheck_mach.LANE_TERM,
                                              certcheck_mach.LANE_BOOL))
                                          else
                                            if o =
                                              ssa_sym.ssa.OP_IS_TAGGED_TUPLE
                                            then
                                              ok (some
                                                (certcheck_mach.LANE_TERM,
                                                certcheck_mach.LANE_TERM,
                                                certcheck_mach.LANE_BOOL))
                                            else
                                              if o = ssa_sym.ssa.OP_BOX_I64
                                              then
                                                ok (some
                                                  (certcheck_mach.LANE_I64,
                                                  certcheck_mach.LANE_NONE,
                                                  certcheck_mach.LANE_TERM))
                                              else
                                                if o = ssa_sym.ssa.OP_UNBOX_I64
                                                then
                                                  ok (some
                                                    (certcheck_mach.LANE_TERM,
                                                    certcheck_mach.LANE_NONE,
                                                    certcheck_mach.LANE_I64))
                                                else
                                                  if o =
                                                    ssa_sym.ssa.OP_FLOAT_BOX
                                                  then
                                                    ok (some
                                                      (certcheck_mach.LANE_F64,
                                                      certcheck_mach.LANE_NONE,
                                                      certcheck_mach.LANE_TERM))
                                                  else
                                                    if o =
                                                      ssa_sym.ssa.OP_FLOAT_UNBOX
                                                    then
                                                      ok (some
                                                        (certcheck_mach.LANE_TERM,
                                                        certcheck_mach.LANE_NONE,
                                                        certcheck_mach.LANE_F64))
                                                    else
                                                      if o =
                                                        ssa_sym.ssa.OP_BOX_BOOL
                                                      then
                                                        ok (some
                                                          (certcheck_mach.LANE_BOOL,
                                                          certcheck_mach.LANE_NONE,
                                                          certcheck_mach.LANE_TERM))
                                                      else ok none
  else
    if o >= ssa_sym.ssa.OP_CMP
    then
      if o < 300#u16
      then
        ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
          certcheck_mach.LANE_BOOL))
      else
        if o = ssa_sym.ssa.OP_ADD_TERM
        then
          ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
            certcheck_mach.LANE_TERM))
        else
          if o = ssa_sym.ssa.OP_SUB_TERM
          then
            ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
              certcheck_mach.LANE_TERM))
          else
            if o = ssa_sym.ssa.OP_MUL_TERM
            then
              ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
                certcheck_mach.LANE_TERM))
            else
              if o = ssa_sym.ssa.OP_TUPLE_GET
              then
                ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
                  certcheck_mach.LANE_TERM))
              else
                if o = ssa_sym.ssa.OP_MAKE_TUPLE
                then
                  ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
                    certcheck_mach.LANE_TERM))
                else
                  if o = ssa_sym.ssa.OP_MAKE_CONS
                  then
                    ok (some (certcheck_mach.LANE_TERM,
                      certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM))
                  else
                    if o = ssa_sym.ssa.OP_LIST
                    then
                      ok (some (certcheck_mach.LANE_TERM,
                        certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM))
                    else
                      if o = ssa_sym.ssa.OP_ADD_I64
                      then
                        ok (some (certcheck_mach.LANE_I64,
                          certcheck_mach.LANE_I64, certcheck_mach.LANE_I64))
                      else
                        if o = ssa_sym.ssa.OP_SUB_I64
                        then
                          ok (some (certcheck_mach.LANE_I64,
                            certcheck_mach.LANE_I64, certcheck_mach.LANE_I64))
                        else
                          if o = ssa_sym.ssa.OP_MUL_I64
                          then
                            ok (some (certcheck_mach.LANE_I64,
                              certcheck_mach.LANE_I64,
                              certcheck_mach.LANE_I64))
                          else
                            if o = ssa_sym.ssa.OP_ADD_I64_WRAP
                            then
                              ok (some (certcheck_mach.LANE_I64,
                                certcheck_mach.LANE_I64,
                                certcheck_mach.LANE_I64))
                            else
                              if o = ssa_sym.ssa.OP_SUB_I64_WRAP
                              then
                                ok (some (certcheck_mach.LANE_I64,
                                  certcheck_mach.LANE_I64,
                                  certcheck_mach.LANE_I64))
                              else
                                if o = ssa_sym.ssa.OP_MUL_I64_WRAP
                                then
                                  ok (some (certcheck_mach.LANE_I64,
                                    certcheck_mach.LANE_I64,
                                    certcheck_mach.LANE_I64))
                                else
                                  if o = ssa_sym.ssa.OP_EQ_I64
                                  then
                                    ok (some (certcheck_mach.LANE_I64,
                                      certcheck_mach.LANE_I64,
                                      certcheck_mach.LANE_BOOL))
                                  else
                                    if o = ssa_sym.ssa.OP_LT_I64
                                    then
                                      ok (some (certcheck_mach.LANE_I64,
                                        certcheck_mach.LANE_I64,
                                        certcheck_mach.LANE_BOOL))
                                    else
                                      if o = ssa_sym.ssa.OP_CONS_HEAD
                                      then
                                        ok (some (certcheck_mach.LANE_TERM,
                                          certcheck_mach.LANE_NONE,
                                          certcheck_mach.LANE_TERM))
                                      else
                                        if o = ssa_sym.ssa.OP_CONS_TAIL
                                        then
                                          ok (some (certcheck_mach.LANE_TERM,
                                            certcheck_mach.LANE_NONE,
                                            certcheck_mach.LANE_TERM))
                                        else
                                          if o = ssa_sym.ssa.OP_TEST_ARITY
                                          then
                                            ok (some (certcheck_mach.LANE_TERM,
                                              certcheck_mach.LANE_TERM,
                                              certcheck_mach.LANE_BOOL))
                                          else
                                            if o =
                                              ssa_sym.ssa.OP_IS_TAGGED_TUPLE
                                            then
                                              ok (some
                                                (certcheck_mach.LANE_TERM,
                                                certcheck_mach.LANE_TERM,
                                                certcheck_mach.LANE_BOOL))
                                            else
                                              if o = ssa_sym.ssa.OP_BOX_I64
                                              then
                                                ok (some
                                                  (certcheck_mach.LANE_I64,
                                                  certcheck_mach.LANE_NONE,
                                                  certcheck_mach.LANE_TERM))
                                              else
                                                if o = ssa_sym.ssa.OP_UNBOX_I64
                                                then
                                                  ok (some
                                                    (certcheck_mach.LANE_TERM,
                                                    certcheck_mach.LANE_NONE,
                                                    certcheck_mach.LANE_I64))
                                                else
                                                  if o =
                                                    ssa_sym.ssa.OP_FLOAT_BOX
                                                  then
                                                    ok (some
                                                      (certcheck_mach.LANE_F64,
                                                      certcheck_mach.LANE_NONE,
                                                      certcheck_mach.LANE_TERM))
                                                  else
                                                    if o =
                                                      ssa_sym.ssa.OP_FLOAT_UNBOX
                                                    then
                                                      ok (some
                                                        (certcheck_mach.LANE_TERM,
                                                        certcheck_mach.LANE_NONE,
                                                        certcheck_mach.LANE_F64))
                                                    else
                                                      if o =
                                                        ssa_sym.ssa.OP_BOX_BOOL
                                                      then
                                                        ok (some
                                                          (certcheck_mach.LANE_BOOL,
                                                          certcheck_mach.LANE_NONE,
                                                          certcheck_mach.LANE_TERM))
                                                      else ok none
    else
      if o = ssa_sym.ssa.OP_ADD_TERM
      then
        ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
          certcheck_mach.LANE_TERM))
      else
        if o = ssa_sym.ssa.OP_SUB_TERM
        then
          ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
            certcheck_mach.LANE_TERM))
        else
          if o = ssa_sym.ssa.OP_MUL_TERM
          then
            ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
              certcheck_mach.LANE_TERM))
          else
            if o = ssa_sym.ssa.OP_TUPLE_GET
            then
              ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
                certcheck_mach.LANE_TERM))
            else
              if o = ssa_sym.ssa.OP_MAKE_TUPLE
              then
                ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
                  certcheck_mach.LANE_TERM))
              else
                if o = ssa_sym.ssa.OP_MAKE_CONS
                then
                  ok (some (certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM,
                    certcheck_mach.LANE_TERM))
                else
                  if o = ssa_sym.ssa.OP_LIST
                  then
                    ok (some (certcheck_mach.LANE_TERM,
                      certcheck_mach.LANE_TERM, certcheck_mach.LANE_TERM))
                  else
                    if o = ssa_sym.ssa.OP_ADD_I64
                    then
                      ok (some (certcheck_mach.LANE_I64,
                        certcheck_mach.LANE_I64, certcheck_mach.LANE_I64))
                    else
                      if o = ssa_sym.ssa.OP_SUB_I64
                      then
                        ok (some (certcheck_mach.LANE_I64,
                          certcheck_mach.LANE_I64, certcheck_mach.LANE_I64))
                      else
                        if o = ssa_sym.ssa.OP_MUL_I64
                        then
                          ok (some (certcheck_mach.LANE_I64,
                            certcheck_mach.LANE_I64, certcheck_mach.LANE_I64))
                        else
                          if o = ssa_sym.ssa.OP_ADD_I64_WRAP
                          then
                            ok (some (certcheck_mach.LANE_I64,
                              certcheck_mach.LANE_I64,
                              certcheck_mach.LANE_I64))
                          else
                            if o = ssa_sym.ssa.OP_SUB_I64_WRAP
                            then
                              ok (some (certcheck_mach.LANE_I64,
                                certcheck_mach.LANE_I64,
                                certcheck_mach.LANE_I64))
                            else
                              if o = ssa_sym.ssa.OP_MUL_I64_WRAP
                              then
                                ok (some (certcheck_mach.LANE_I64,
                                  certcheck_mach.LANE_I64,
                                  certcheck_mach.LANE_I64))
                              else
                                if o = ssa_sym.ssa.OP_EQ_I64
                                then
                                  ok (some (certcheck_mach.LANE_I64,
                                    certcheck_mach.LANE_I64,
                                    certcheck_mach.LANE_BOOL))
                                else
                                  if o = ssa_sym.ssa.OP_LT_I64
                                  then
                                    ok (some (certcheck_mach.LANE_I64,
                                      certcheck_mach.LANE_I64,
                                      certcheck_mach.LANE_BOOL))
                                  else
                                    if o = ssa_sym.ssa.OP_CONS_HEAD
                                    then
                                      ok (some (certcheck_mach.LANE_TERM,
                                        certcheck_mach.LANE_NONE,
                                        certcheck_mach.LANE_TERM))
                                    else
                                      if o = ssa_sym.ssa.OP_CONS_TAIL
                                      then
                                        ok (some (certcheck_mach.LANE_TERM,
                                          certcheck_mach.LANE_NONE,
                                          certcheck_mach.LANE_TERM))
                                      else
                                        if o = ssa_sym.ssa.OP_TEST_ARITY
                                        then
                                          ok (some (certcheck_mach.LANE_TERM,
                                            certcheck_mach.LANE_TERM,
                                            certcheck_mach.LANE_BOOL))
                                        else
                                          if o = ssa_sym.ssa.OP_IS_TAGGED_TUPLE
                                          then
                                            ok (some (certcheck_mach.LANE_TERM,
                                              certcheck_mach.LANE_TERM,
                                              certcheck_mach.LANE_BOOL))
                                          else
                                            if o = ssa_sym.ssa.OP_BOX_I64
                                            then
                                              ok (some
                                                (certcheck_mach.LANE_I64,
                                                certcheck_mach.LANE_NONE,
                                                certcheck_mach.LANE_TERM))
                                            else
                                              if o = ssa_sym.ssa.OP_UNBOX_I64
                                              then
                                                ok (some
                                                  (certcheck_mach.LANE_TERM,
                                                  certcheck_mach.LANE_NONE,
                                                  certcheck_mach.LANE_I64))
                                              else
                                                if o = ssa_sym.ssa.OP_FLOAT_BOX
                                                then
                                                  ok (some
                                                    (certcheck_mach.LANE_F64,
                                                    certcheck_mach.LANE_NONE,
                                                    certcheck_mach.LANE_TERM))
                                                else
                                                  if o =
                                                    ssa_sym.ssa.OP_FLOAT_UNBOX
                                                  then
                                                    ok (some
                                                      (certcheck_mach.LANE_TERM,
                                                      certcheck_mach.LANE_NONE,
                                                      certcheck_mach.LANE_F64))
                                                  else
                                                    if o =
                                                      ssa_sym.ssa.OP_BOX_BOOL
                                                    then
                                                      ok (some
                                                        (certcheck_mach.LANE_BOOL,
                                                        certcheck_mach.LANE_NONE,
                                                        certcheck_mach.LANE_TERM))
                                                    else ok none

/-- [beamc_core::certcheck_mach::node_lane]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1010:0-1034:1 -/
def certcheck_mach.node_lane
  (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (f : BeamcCore.Opt.ssa.SsaFunction) (x : Std.U32) :
  Result Std.U8
  := do
  let i ← lift (UScalar.cast .Usize x)
  let i1 := alloc.vec.Vec.len ar.nodes
  if i >= i1
  then ok certcheck_mach.LANE_NONE
  else
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        BeamcCore.Opt.ssa_sym.sym.Node) ar.nodes i
    match n with
    | BeamcCore.Opt.ssa_sym.sym.Node.Val v =>
      let vi ← lift (UScalar.cast .Usize v)
      let i2 := alloc.vec.Vec.len f.val_types
      if vi < i2
      then
        let vt ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            BeamcCore.Opt.ssa.ValType) f.val_types vi
        certcheck_mach.type_lane vt
      else ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.Int _ => ok certcheck_mach.LANE_TERM
    | BeamcCore.Opt.ssa_sym.sym.Node.AtomC _ => ok certcheck_mach.LANE_TERM
    | BeamcCore.Opt.ssa_sym.sym.Node.NilC => ok certcheck_mach.LANE_TERM
    | BeamcCore.Opt.ssa_sym.sym.Node.FloatC _ => ok certcheck_mach.LANE_TERM
    | BeamcCore.Opt.ssa_sym.sym.Node.LitC _ => ok certcheck_mach.LANE_TERM
    | BeamcCore.Opt.ssa_sym.sym.Node.I64C _ => ok certcheck_mach.LANE_I64
    | BeamcCore.Opt.ssa_sym.sym.Node.BoolC _ => ok certcheck_mach.LANE_BOOL
    | BeamcCore.Opt.ssa_sym.sym.Node.F64C _ => ok certcheck_mach.LANE_F64
    | BeamcCore.Opt.ssa_sym.sym.Node.Op o _ _ =>
      let o1 ← certcheck_mach.op_lanes o
      match o1 with
      | none => ok certcheck_mach.LANE_NONE
      | some t => let (_, _, r) := t
                  ok r
    | BeamcCore.Opt.ssa_sym.sym.Node.Fails _ _ _ => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.Imm _ => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.Fresh _ => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.SpEntry => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.Ctx => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.Csr _ => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.CallRet _ _ => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.CallExc _ => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.Add _ _ => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.Sub _ _ => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.And _ _ => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.Or _ _ => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.Xor _ _ => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.Mul _ _ => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.Shift _ _ _ => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.Load _ _ => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.SetCC _ _ _ => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.Literal _ => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.XEntry _ => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.XRet => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.PrimDesc _ => ok certcheck_mach.LANE_NONE
    | BeamcCore.Opt.ssa_sym.sym.Node.Opaque _ _ _ => ok certcheck_mach.LANE_NONE

/-- [beamc_core::certcheck_mach::op_fits]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1037:0-1052:1 -/
def certcheck_mach.op_fits
  (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (f : BeamcCore.Opt.ssa.SsaFunction) (o : Std.U16) (x : Std.U32)
  (y : Std.U32) :
  Result Bool
  := do
  let o1 ← certcheck_mach.op_lanes o
  match o1 with
  | none => ok false
  | some t =>
    let (la, lb, _) := t
    let i ← certcheck_mach.node_lane ar f x
    if i != la
    then ok false
    else
      if y = ssa_sym.sym.NONE
      then ok true
      else
        if lb = certcheck_mach.LANE_NONE
        then ok false
        else let i1 ← certcheck_mach.node_lane ar f y
             ok (i1 = lb)

/-- [beamc_core::certcheck_mach::node_typed]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1055:0-1067:1 -/
def certcheck_mach.node_typed
  (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (f : BeamcCore.Opt.ssa.SsaFunction) (n : BeamcCore.Opt.ssa_sym.sym.Node) :
  Result Bool
  := do
  match n with
  | BeamcCore.Opt.ssa_sym.sym.Node.Val _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.Int _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.AtomC _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.NilC => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.FloatC _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.LitC _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.I64C _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.BoolC _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.F64C _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.Op o a b =>
    if o = ssa_sym.ssa.OP_MAKE_TUPLE
    then certcheck_mach.op_fits ar f o b a
    else certcheck_mach.op_fits ar f o a b
  | BeamcCore.Opt.ssa_sym.sym.Node.Fails o a b => certcheck_mach.op_fits ar f o a b
  | BeamcCore.Opt.ssa_sym.sym.Node.Imm _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.Fresh _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.SpEntry => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.Ctx => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.Csr _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.CallRet _ _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.CallExc _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.Add _ _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.Sub _ _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.And _ _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.Or _ _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.Xor _ _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.Mul _ _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.Shift _ _ _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.Load _ _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.SetCC _ _ _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.Literal _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.XEntry _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.XRet => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.PrimDesc _ => ok true
  | BeamcCore.Opt.ssa_sym.sym.Node.Opaque _ _ _ => ok true

/-- [beamc_core::certcheck_mach::typed_ops_ok]: loop body 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1075:4-1080:5
    Visibility: public -/
@[rust_loop_body]
def certcheck_mach.typed_ops_ok_loop.body
  (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (f : BeamcCore.Opt.ssa.SsaFunction) (ok1 : Bool) (i : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize) Bool)
  := do
  let i1 := alloc.vec.Vec.len ar.nodes
  if i < i1
  then
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        BeamcCore.Opt.ssa_sym.sym.Node) ar.nodes i
    let b ← certcheck_mach.node_typed ar f n
    let ok2 ← if b
                then ok ok1
                else ok false
    let i2 ← i + 1#usize
    ok (cont (ok2, i2))
  else ok (done ok1)

/-- [beamc_core::certcheck_mach::typed_ops_ok]: loop 0:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1075:4-1080:5
    Visibility: public -/
@[rust_loop]
def certcheck_mach.typed_ops_ok_loop
  (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (f : BeamcCore.Opt.ssa.SsaFunction) (ok1 : Bool) (i : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (ok2, i1) => certcheck_mach.typed_ops_ok_loop.body ar f ok2 i1)
    (ok1, i)

/-- [beamc_core::certcheck_mach::typed_ops_ok]:
    Source: 'crates/beamc-core/src/certcheck_mach.rs', lines 1072:0-1082:1
    Visibility: public -/
@[reducible]
def certcheck_mach.typed_ops_ok
  (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (f : BeamcCore.Opt.ssa.SsaFunction) : Result Bool := do
  certcheck_mach.typed_ops_ok_loop ar f true 0#usize

end BeamcCore.CertCheck

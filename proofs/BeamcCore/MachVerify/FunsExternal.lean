module
public import BeamcCore.MachVerify.Types
public import BeamcCore.Abi.Funs
public import BeamcCore.Beam.Funs
public import BeamcCore.Encode.Funs
public import BeamcCore.Opt.Funs
public import BeamcCore.Mach.Funs
public import BeamcCore.LowerRt.StackMap
@[expose] public section

open Aeneas Aeneas.Std Result

/-! The calls of `mach_verify::linear::linear_check` that the `mach-verify` slice extracts
`--opaque` (`MACH_VERIFY_OPAQUE` in `extract.sh`): the stage slices' translations of the same
Rust functions, and the std functions the other slices already model. Hand-written,
axiom-free. -/

namespace BeamcCore.MachVerify

/-- `core::cmp::PartialEq<bool>::ne` (as in the Opt slice). -/
def Bool.Insts.CoreCmpPartialEqBool.ne := BeamcCore.Opt.Bool.Insts.CoreCmpPartialEqBool.ne

/-- `u8::count_ones` (the Encode slice's model). -/
def core.num.U8.count_ones := _root_.core.num.U8.count_ones

/-- `Option<T>: PartialEq` (the LowerRt slice's translation of the std body). -/
def core.option.Option.Insts.CoreCmpPartialEqOption.eq {T : Type _}
    (cmpPartialEqInst : core.cmp.PartialEq T T) (self other : Option T) : Result Bool :=
  BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq cmpPartialEqInst self other

/-- `Result::is_err`. -/
def core.result.Result.is_err {T : Type _} {E : Type _} (r : core.result.Result T E) :
    Result Bool :=
  match r with
  | .Ok _ => ok false
  | .Err _ => ok true

/-- `str::as_bytes` (the Beam slice's model). -/
def core.str.Str.as_bytes := _root_.core.str.Str.as_bytes

/-- `String: Deref<Target = str>` (the Beam slice's model). -/
def alloc.string.String.Insts.CoreOpsDerefDerefStr.deref :=
  _root_.alloc.string.String.Insts.CoreOpsDerefDerefStr.deref

/-- `abi::encode_small` (Abi slice). -/
def abi.encode_small := beamc_core.abi.encode_small

/-- `abi::encode_atom` (Abi slice). -/
def abi.encode_atom := beamc_core.abi.encode_atom

/-- `abi_names::direct_bif::call_key` (Mach slice). -/
def abi_names.direct_bif.call_key := BeamcCore.Mach.abi_names.direct_bif.call_key

/-- `abi_names::direct_bif::lookup` (Mach slice). -/
def abi_names.direct_bif.lookup := BeamcCore.Mach.abi_names.direct_bif.lookup

/-- `beam::keys::cmp_bytes` (Beam slice). -/
def beam.keys.cmp_bytes := beamc_core.beam.keys.cmp_bytes

/-- `lower_rt::stackmap_check::verify_lower_rt` (LowerRt slice). -/
def lower_rt.stackmap_check.verify_lower_rt :=
  BeamcCore.LowerRt.lower_rt.stackmap_check.verify_lower_rt

/-- `lower_rt::bs_webs_lv` (Mach slice). -/
def lower_rt.bs_webs_lv := BeamcCore.Mach.lower_rt.bs_webs_lv

/-- `lower_rt::compute_liveness` (Opt slice). -/
def lower_rt.compute_liveness := BeamcCore.Opt.lower_rt.compute_liveness

/-- `mach::reg_info` (Mach slice). -/
def mach.reg_info := BeamcCore.Mach.mach.reg_info

/-- `mach::csr_regs` (Mach slice). -/
def mach.csr_regs := BeamcCore.Mach.mach.csr_regs

/-- `mach::validate_regalloc_w` (Mach slice). -/
def mach.validate_regalloc_w := BeamcCore.Mach.mach.validate_regalloc_w

/-- `String::from(&str)`, `String::push`, `String::push_str` (the Beam slice's models), for
the strict check's error text (`check_program_strict`, `strict_result`). -/
def alloc.string.String.Insts.CoreConvertFromShared0Str.from :=
  _root_.alloc.string.String.Insts.CoreConvertFromShared0Str.from
def alloc.string.String.push := _root_.alloc.string.String.push
def alloc.string.String.push_str := _root_.alloc.string.String.push_str

/-- `Option<T>: Clone` (the Opt slice's translation of the std body). -/
def core.option.Option.Insts.CoreCloneClone.clone {T : Type _}
    (cloneCloneInst : core.clone.Clone T) (self : Option T) : Result (Option T) :=
  BeamcCore.Opt.core.option.Option.Insts.CoreCloneClone.clone cloneCloneInst self

end BeamcCore.MachVerify

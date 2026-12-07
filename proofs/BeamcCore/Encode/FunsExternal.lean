module
public import Aeneas
@[expose] public section

open Aeneas Aeneas.Std Result

/-- Rust's byte population count counts the set bits at indices zero through seven. -/
@[rust_fun "core::num::{u8}::count_ones"]
def core.num.U8.count_ones (value : U8) : Result U32 :=
  ok { bv := BitVec.ofNat 32 ((List.range 8).countP value.bv.getLsbD) }

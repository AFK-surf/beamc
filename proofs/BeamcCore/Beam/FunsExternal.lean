-- Models of the Rust standard-library functions that the extracted `beamc_core::beam` slice
-- calls and that the Aeneas standard library does not model yet.
--
-- These are *definitions* (not axioms): each one is a total model of the Rust function.
-- Rust `String`s are modelled by Lean `String`s (as in the Aeneas standard library) and
-- `&str` by its UTF-8 bytes (`Str = Slice U8`). The only way the modelled Rust functions can
-- panic is capacity overflow (> `isize::MAX` bytes), which cannot happen for the inputs of
-- the frontend (bounded by the `.beam` file size); the models are total.
module
public import Aeneas
public import BeamcCore.Beam.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.setOption false

namespace beamc_core

/-- Bytes of a byte slice as a `ByteArray`. -/
def bytesOf (l : List Std.U8) : ByteArray := ⟨(l.map (fun b => UInt8.ofNat b.val)).toArray⟩

/-- The UTF-8 text of a Rust `&str` (a `&str` is always valid UTF-8; an invalid byte
sequence, which safe Rust cannot produce, maps to the empty string). -/
def strText (s : Str) : String :=
  match String.fromUTF8? (bytesOf s.val) with
  | some t => t
  | none => ""

/-- The UTF-8 bytes of a Lean string, as Rust bytes. -/
def utf8Bytes (s : String) : List Std.U8 :=
  s.toUTF8.toList.map (fun b => ⟨BitVec.ofNat 8 b.toNat⟩)

end beamc_core

open beamc_core

/-- [core::char::convert::{impl core::convert::From<u8> for char}::from]: the code point
`U+0000..=U+00FF` with the byte's value (Latin-1). -/
@[rust_fun "core::char::convert::{core::convert::From<char, u8>}::from"]
def Char.Insts.CoreConvertFromU8.from (b : Std.U8) : Result Char :=
  ok (Char.ofNat b.val)

/-- [core::str::{str}::as_bytes]: a `&str` *is* its UTF-8 bytes. -/
@[rust_fun "core::str::{str}::as_bytes"]
def core.str.Str.as_bytes (s : Str) : Result (Slice Std.U8) :=
  ok s

/-- [alloc::string::{alloc::string::String}::with_capacity]: an empty string. -/
@[rust_fun "alloc::string::{alloc::string::String}::with_capacity"]
def alloc.string.String.with_capacity (_n : Std.Usize) : Result String :=
  ok ""

/-- [alloc::string::{alloc::string::String}::from_utf8] -/
@[rust_fun "alloc::string::{alloc::string::String}::from_utf8"]
def alloc.string.String.from_utf8 (v : alloc.vec.Vec Std.U8) :
    Result (core.result.Result String alloc.string.FromUtf8Error) :=
  match String.fromUTF8? (bytesOf v.val) with
  | some s => ok (.Ok s)
  | none => ok (.Err ⟨v⟩)

/-- [alloc::string::{alloc::string::String}::push_str] -/
@[rust_fun "alloc::string::{alloc::string::String}::push_str"]
def alloc.string.String.push_str (s : String) (t : Str) : Result String :=
  ok (s ++ strText t)

/-- [alloc::string::{alloc::string::String}::push] -/
@[rust_fun "alloc::string::{alloc::string::String}::push"]
def alloc.string.String.push (s : String) (c : Char) : Result String :=
  ok (s.push c)

/-- [alloc::string::{impl core::clone::Clone for alloc::string::String}::clone] -/
@[rust_fun "alloc::string::{core::clone::Clone<alloc::string::String>}::clone"]
def alloc.string.String.Insts.CoreCloneClone.clone (s : String) : Result String :=
  ok s

/-- [alloc::string::{impl core::cmp::PartialEq<str> for alloc::string::String}::eq]:
byte-wise equality, exactly as Rust. -/
@[rust_fun
  "alloc::string::{core::cmp::PartialEq<alloc::string::String, str>}::eq"]
def alloc.string.String.Insts.CoreCmpPartialEqStr.eq (s : String) (t : Str) : Result Bool :=
  ok (utf8Bytes s == t.val)

/-- [alloc::string::{impl core::cmp::PartialEq<&'_0 str> for alloc::string::String}::eq] -/
@[rust_fun
  "alloc::string::{core::cmp::PartialEq<alloc::string::String, &'0 str>}::eq"]
def alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq (s : String) (t : Str) :
    Result Bool :=
  ok (utf8Bytes s == t.val)

/-- [alloc::string::{impl core::ops::deref::Deref<str> for alloc::string::String}::deref]:
the string's UTF-8 bytes (a Rust `String` is at most `isize::MAX` bytes long). -/
@[rust_fun
  "alloc::string::{core::ops::deref::Deref<alloc::string::String, str>}::deref"]
def alloc.string.String.Insts.CoreOpsDerefDerefStr.deref (s : String) : Result Str :=
  if h : (utf8Bytes s).length ≤ Usize.max then ok (Slice.from (utf8Bytes s) h)
  else fail .integerOverflow

/-- [alloc::string::{impl core::convert::From<&'_0 str> for alloc::string::String}::from] -/
@[rust_fun
  "alloc::string::{core::convert::From<alloc::string::String, &'0 str>}::from"]
def alloc.string.String.Insts.CoreConvertFromShared0Str.from (t : Str) : Result String :=
  ok (strText t)

def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type u} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | some value => ok (.Continue value)
  | none => ok (.Break none)

def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    (T : Type u) : Option Never → Result (Option T)
  | none => ok none
  | some impossible => nomatch impossible

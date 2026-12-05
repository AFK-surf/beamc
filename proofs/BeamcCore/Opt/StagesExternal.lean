module
public import BeamcCore.Opt.StagesTypes
@[expose] public section

open Aeneas.Std

namespace BeamcCore.Opt

def alloc.string.String.push_str (text : String) (suffix : Str) : Result String :=
  _root_.alloc.string.String.push_str text suffix

def alloc.string.String.push (text : String) (character : Char) : Result String :=
  _root_.alloc.string.String.push text character

def alloc.string.String.Insts.CoreConvertFromShared0Str.from (text : Str) : Result String :=
  _root_.alloc.string.String.Insts.CoreConvertFromShared0Str.from text

def alloc.string.String.Insts.CoreCloneClone.clone (text : String) : Result String :=
  _root_.alloc.string.String.Insts.CoreCloneClone.clone text

def alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq (text : String) (other : Str) :
    Result Bool := do
  let otherStr ← _root_.alloc.string.String.Insts.CoreConvertFromShared0Str.from other
  Result.ok (text == otherStr)

/-- The extracted vector model stores its elements without allocator capacity. -/
def alloc.vec.Vec.clear {T : Type _} (_allocator : Type _) (_values : alloc.vec.Vec T) :
    Result (alloc.vec.Vec T) :=
  Result.ok (alloc.vec.Vec.new T)

end BeamcCore.Opt

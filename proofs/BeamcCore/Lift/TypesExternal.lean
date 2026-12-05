module
public import Aeneas
@[expose] public section

/-- An uninitialized slot has no value. The lifted code initializes every
slot allocated for a boxed array before it uses the array. -/
abbrev core.mem.maybe_uninit.MaybeUninit (T : Type u) := Option T

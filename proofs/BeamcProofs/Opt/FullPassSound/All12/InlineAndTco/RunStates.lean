import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.SsaFixtures

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco

open Aeneas Aeneas.Std BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram.ArithmeticRun (initialStats)

private def wordBitSet (word : U64) : opt.util.BitSet :=
  ⟨alloc.vec.Vec.from [word] (by scalar_tac)⟩

private def fixtureRun (program : ssa.SsaProgram) (facts : opt.facts.Facts)
    (keys : alloc.vec.Vec opt.inline.InlineKey) : opt.OptRun where
  p := program
  fx := facts
  st := initialStats
  origin := alloc.vec.Vec.new _
  input_bad := wordBitSet 0#u64
  keys := keys
  specs := alloc.vec.Vec.new _
  no_spec := ⟨alloc.vec.Vec.new _⟩
  fell_back := false
  empty := false

private def emptyRoundExclusions : opt.util.BitSet :=
  ⟨alloc.vec.Vec.from [0#u64, 0#u64] (by scalar_tac)⟩

namespace Inline

private def unknownValues : alloc.vec.Vec witness.ValFact :=
  alloc.vec.Vec.from [.Any, .Any] (by scalar_tac)

private def constantReturn : alloc.vec.Vec witness.ValFact :=
  alloc.vec.Vec.from [.Any, .SmallInt 15#i64 15#i64] (by scalar_tac)

def begun : opt.OptRun :=
  fixtureRun inlineBeforeProg
    { vals := alloc.vec.Vec.from [unknownValues, unknownValues] (by scalar_tac)
      rets := alloc.vec.Vec.from
        [alloc.vec.Vec.from [.Any] (by scalar_tac), alloc.vec.Vec.from [.Any] (by scalar_tac)]
        (by scalar_tac)
      exec := alloc.vec.Vec.from [wordBitSet 1#u64, wordBitSet 1#u64] (by scalar_tac)
      accepted := wordBitSet 0#u64 }
    (alloc.vec.Vec.from [{ caller := 0#u32, dst0 := 1#u32, callee := 1#u32 }] (by scalar_tac))

def folded : opt.OptRun :=
  { begun with
    fx := { begun.fx with vals := alloc.vec.Vec.from [unknownValues, constantReturn] (by scalar_tac) }
    origin := alloc.vec.Vec.from [0#u32, 1#u32] (by scalar_tac) }

/-- Inline the callee body and keep its return join until the scalar cleanup. -/
def inlinedMain : ssa.SsaFunction :=
  { inlineMainBeforeFn with
    val_types := inlineMainAfterFn.val_types
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.new _
          term := .Jump 2#u32 (alloc.vec.Vec.new _) },
        { id := 1#u32
          params := alloc.vec.Vec.from [1#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac)) },
        { id := 2#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.from [.ConstSmall 3#u32 15#i64] (by scalar_tac)
          term := .Jump 1#u32 (alloc.vec.Vec.from [3#u32] (by scalar_tac)) } ] (by scalar_tac) }

def inlined : opt.OptRun :=
  { folded with
    p := { inlineBeforeProg with
      functions := alloc.vec.Vec.from [inlinedMain, inlineHelperFn] (by scalar_tac) }
    fx := { folded.fx with
      vals := alloc.vec.Vec.from
        [alloc.vec.Vec.from [.Any, .Any, .Any, .SmallInt 15#i64 15#i64] (by scalar_tac),
         constantReturn] (by scalar_tac)
      exec := alloc.vec.Vec.from [wordBitSet 7#u64, wordBitSet 1#u64] (by scalar_tac) }
    st := inlineExpectedStats }

def prepared : opt.OptRun := { inlined with no_spec := emptyRoundExclusions }

def collapsed : opt.OptRun :=
  { prepared with
    p := inlineAfterProg
    fx := { prepared.fx with
      vals := alloc.vec.Vec.from
        [alloc.vec.Vec.from [.Any, .SmallInt 15#i64 15#i64, .Any, .SmallInt 15#i64 15#i64]
          (by scalar_tac), constantReturn] (by scalar_tac) } }

def stable : opt.OptRun :=
  { collapsed with
    fx := { collapsed.fx with
      exec := alloc.vec.Vec.from [wordBitSet 1#u64, wordBitSet 1#u64] (by scalar_tac) } }

end Inline

namespace TailCall

private def unknownValue : alloc.vec.Vec witness.ValFact := alloc.vec.Vec.from [.Any] (by scalar_tac)

def begun : opt.OptRun :=
  fixtureRun tcoBeforeProg
    { vals := alloc.vec.Vec.from [unknownValue] (by scalar_tac)
      rets := alloc.vec.Vec.from [unknownValue] (by scalar_tac)
      exec := alloc.vec.Vec.from [wordBitSet 1#u64] (by scalar_tac)
      accepted := wordBitSet 0#u64 }
    (alloc.vec.Vec.new _)

def folded : opt.OptRun :=
  { begun with origin := alloc.vec.Vec.from [0#u32] (by scalar_tac) }

/-- Loop headers retain the incoming argument until the scalar cleanup sees it is unused. -/
def withLoopHeader : ssa.SsaFunction :=
  { tcoBeforeFn with
    val_types := tcoAfterFn.val_types
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [1#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.new _
          term := .Jump 1#u32 (alloc.vec.Vec.from [1#u32] (by scalar_tac)) },
        { id := 1#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from [.RedsCheck 1#u32] (by scalar_tac)
          term := .Jump 1#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac)) } ] (by scalar_tac) }

def converted : opt.OptRun :=
  { folded with
    p := { tcoBeforeProg with functions := alloc.vec.Vec.from [withLoopHeader] (by scalar_tac) }
    fx := { folded.fx with
      vals := alloc.vec.Vec.from [alloc.vec.Vec.from [.Any, .Any] (by scalar_tac)] (by scalar_tac)
      exec := alloc.vec.Vec.from [wordBitSet 3#u64] (by scalar_tac) }
    st := tcoExpectedStats }

def prepared : opt.OptRun := { converted with no_spec := emptyRoundExclusions }

def stable : opt.OptRun := { prepared with p := tcoAfterProg }

end TailCall

end BeamcProofs.Opt.FullPassSound.InlineAndTco

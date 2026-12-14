/-
R10 witness for `LoaderShape` (`Top/LoaderShape.lean`): a module compiled by OTP 29.1.2 `erlc`
satisfies it. The module is the `w.erl` below; `wModule` is what `beam::decode_module` returns for
the `.beam` that `erlc w.erl` writes, transcribed field by field (`code`, `atoms`, the tables and
the counts; the literal, line and type chunks are left empty, as `LoaderShape` does not read them).

```erlang
-module(w).
-export([f/1, g/2]).
f(X) when is_integer(X) ->
    receive {X, Y} -> Y after 0 -> none end;
f(_) -> other.
g(A, B) ->
    C = h(A), D = h(B), E = h(C),
    {fun() -> C + E end, D, 1.5 * A}.
h(X) -> X.
```

It has an instruction of every group but `allocate_heap` and `trim`: `is_integer` 45 (F2),
`timeout` 22 (F6), `init_yregs` 172 (F1) and two `test_heap` 16 with an allocation list (S1).
-/
import BeamcProofs.Top.LoaderShape

namespace BeamcProofs.Top.Loader.Witness

open Aeneas.Std BeamcProofs.Spec FullMachine
open beamc_core.beam (BeamArg BeamInstr BeamModule)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def vec (xs : List α) (fits : xs.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec α :=
  alloc.vec.Vec.from xs fits

/-- The `Code` chunk of `w.beam` as `beam::decode_module` returns it. -/
def wCode : List BeamInstr := [
    ⟨1#u16, vec [.Unsigned 1#u64]⟩,
    ⟨153#u16, vec [.Unsigned 1#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64]⟩,
    ⟨1#u16, vec [.Unsigned 2#u64]⟩,
    ⟨45#u16, vec [.Label 6#u32, .XReg 0#u32]⟩,
    ⟨12#u16, vec [.Unsigned 1#u64, .Unsigned 1#u64]⟩,
    ⟨64#u16, vec [.XReg 0#u32, .YReg 0#u32]⟩,
    ⟨1#u16, vec [.Unsigned 3#u64]⟩,
    ⟨23#u16, vec [.Label 5#u32, .XReg 0#u32]⟩,
    ⟨57#u16, vec [.Label 4#u32, .XReg 0#u32]⟩,
    ⟨58#u16, vec [.Label 4#u32, .XReg 0#u32, .Unsigned 2#u64]⟩,
    ⟨66#u16, vec [.XReg 0#u32, .Unsigned 0#u64, .XReg 1#u32]⟩,
    ⟨43#u16, vec [.Label 4#u32, .XReg 1#u32, .TypedReg 0#u32 true 1#u32]⟩,
    ⟨66#u16, vec [.XReg 0#u32, .Unsigned 1#u64, .XReg 0#u32]⟩,
    ⟨21#u16, vec []⟩,
    ⟨18#u16, vec [.Unsigned 1#u64]⟩,
    ⟨19#u16, vec []⟩,
    ⟨1#u16, vec [.Unsigned 4#u64]⟩,
    ⟨24#u16, vec [.Label 3#u32]⟩,
    ⟨1#u16, vec [.Unsigned 5#u64]⟩,
    ⟨22#u16, vec []⟩,
    ⟨64#u16, vec [.Atom 2#u32, .XReg 0#u32]⟩,
    ⟨18#u16, vec [.Unsigned 1#u64]⟩,
    ⟨19#u16, vec []⟩,
    ⟨1#u16, vec [.Unsigned 6#u64]⟩,
    ⟨64#u16, vec [.Atom 3#u32, .XReg 0#u32]⟩,
    ⟨19#u16, vec []⟩,
    ⟨1#u16, vec [.Unsigned 7#u64]⟩,
    ⟨153#u16, vec [.Unsigned 2#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 4#u32, .Unsigned 2#u64]⟩,
    ⟨1#u16, vec [.Unsigned 8#u64]⟩,
    ⟨12#u16, vec [.Unsigned 3#u64, .Unsigned 2#u64]⟩,
    ⟨172#u16, vec [.List (vec [.YReg 0#u32])]⟩,
    ⟨64#u16, vec [.XReg 1#u32, .YReg 1#u32]⟩,
    ⟨64#u16, vec [.XReg 0#u32, .YReg 2#u32]⟩,
    ⟨153#u16, vec [.Unsigned 3#u64]⟩,
    ⟨4#u16, vec [.Unsigned 1#u64, .Label 10#u32]⟩,
    ⟨169#u16, vec [.YReg 1#u32, .XReg 0#u32]⟩,
    ⟨153#u16, vec [.Unsigned 4#u64]⟩,
    ⟨4#u16, vec [.Unsigned 1#u64, .Label 10#u32]⟩,
    ⟨64#u16, vec [.XReg 0#u32, .YReg 0#u32]⟩,
    ⟨64#u16, vec [.YReg 1#u32, .XReg 0#u32]⟩,
    ⟨153#u16, vec [.Unsigned 5#u64]⟩,
    ⟨4#u16, vec [.Unsigned 1#u64, .Label 10#u32]⟩,
    ⟨16#u16, vec [.AllocList (vec [(0#u32, 2#u32), (1#u32, 0#u32), (2#u32, 1#u32)]), .Unsigned 1#u64]⟩,
    ⟨171#u16, vec [.Unsigned 0#u64, .XReg 0#u32, .List (vec [.YReg 1#u32, .XReg 0#u32])]⟩,
    ⟨153#u16, vec [.Unsigned 6#u64]⟩,
    ⟨97#u16, vec [.YReg 2#u32, .FReg 0#u32]⟩,
    ⟨96#u16, vec [.LiteralRef 0#u32, .FReg 1#u32]⟩,
    ⟨100#u16, vec [.Label 0#u32, .FReg 0#u32, .FReg 1#u32, .FReg 0#u32]⟩,
    ⟨16#u16, vec [.AllocList (vec [(0#u32, 4#u32), (1#u32, 1#u32), (2#u32, 0#u32)]), .Unsigned 1#u64]⟩,
    ⟨96#u16, vec [.FReg 0#u32, .XReg 1#u32]⟩,
    ⟨164#u16, vec [.XReg 0#u32, .List (vec [.XReg 0#u32, .YReg 0#u32, .XReg 1#u32])]⟩,
    ⟨18#u16, vec [.Unsigned 3#u64]⟩,
    ⟨19#u16, vec []⟩,
    ⟨1#u16, vec [.Unsigned 9#u64]⟩,
    ⟨153#u16, vec [.Unsigned 7#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 5#u32, .Unsigned 1#u64]⟩,
    ⟨1#u16, vec [.Unsigned 10#u64]⟩,
    ⟨19#u16, vec []⟩,
    ⟨1#u16, vec [.Unsigned 11#u64]⟩,
    ⟨153#u16, vec [.Unsigned 0#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 6#u32, .Unsigned 0#u64]⟩,
    ⟨1#u16, vec [.Unsigned 12#u64]⟩,
    ⟨64#u16, vec [.Atom 0#u32, .XReg 0#u32]⟩,
    ⟨78#u16, vec [.Unsigned 1#u64, .Unsigned 0#u64]⟩,
    ⟨1#u16, vec [.Unsigned 13#u64]⟩,
    ⟨153#u16, vec [.Unsigned 0#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 6#u32, .Unsigned 1#u64]⟩,
    ⟨1#u16, vec [.Unsigned 14#u64]⟩,
    ⟨64#u16, vec [.XReg 0#u32, .XReg 1#u32]⟩,
    ⟨64#u16, vec [.Atom 0#u32, .XReg 0#u32]⟩,
    ⟨78#u16, vec [.Unsigned 2#u64, .Unsigned 1#u64]⟩,
    ⟨1#u16, vec [.Unsigned 15#u64]⟩,
    ⟨153#u16, vec [.Unsigned 6#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 9#u32, .Unsigned 2#u64]⟩,
    ⟨1#u16, vec [.Unsigned 16#u64]⟩,
    ⟨125#u16, vec [.Label 0#u32, .Unsigned 2#u64, .Unsigned 2#u64, .XReg 0#u32, .XReg 1#u32, .XReg 0#u32]⟩,
    ⟨19#u16, vec []⟩,
    ⟨3#u16, vec []⟩]

def wModule : BeamModule where
  «name» := "w"
  atoms := vec ["w", "f", "none", "other", "g", "h", "module_info", "erlang", "get_module_info",
    "-g/2-fun-0-", "+"]
  exports := vec [⟨6#u32, 1#u32, 14#u32⟩, ⟨6#u32, 0#u32, 12#u32⟩, ⟨4#u32, 2#u32, 8#u32⟩,
    ⟨1#u32, 1#u32, 2#u32⟩]
  imports := vec [⟨7#u32, 8#u32, 1#u32⟩, ⟨7#u32, 8#u32, 2#u32⟩, ⟨7#u32, 10#u32, 2#u32⟩]
  funs := vec [⟨9#u32, 2#u32, 16#u32, 0#u32, 2#u32, 18513399#u32⟩]
  literals := vec []
  records := vec []
  lines := vec []
  type_chunk := vec []
  code := vec wCode (by rw [show wCode.length = 80 from rfl]; scalar_tac)
  max_opcode := 181#u32
  label_count := 17#u32
  function_count := 6#u32
  locals := vec [⟨9#u32, 2#u32, 16#u32⟩, ⟨5#u32, 1#u32, 10#u32⟩]
  strings := vec []
  line_files := vec []
  meta_chunk := vec []
  attr_chunk := vec []
  cinf_chunk := vec []
  on_load := none
  nifs := vec []
  code_format := 0#u32

/-- The link of a program made of `w` alone: its atoms in table order. -/
def wLink : Frontend.Linkage := ⟨wModule.atoms.val, fun _ _ _ => false, fun _ => none, fun _ => 0⟩

theorem witness (literals : List (Option FullVal)) : LoaderShape wLink wModule literals := by
  intro ctx hctx index ins hins
  have hcomp : Frontend.moduleContext wLink wModule literals =
      some ⟨wLink, wModule, 0, literals, Frontend.instructionOffsets wModule⟩ := rfl
  rw [hcomp] at hctx
  cases hctx
  have hmem : ins ∈ wCode := List.mem_of_getElem? hins
  simp only [wCode, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    refine ⟨fun hop => ?_, fun hop => ?_, fun hop => ?_, fun hop => ?_⟩
  all_goals try exact absurd hop (by decide)
  -- `is_integer` 45: a real fail label and an X register.
  · exact (show LabelOk _ (.Label 6#u32) ∧ SrcOk _ (.XReg 0#u32) from ⟨rfl, rfl⟩)
  -- `timeout` 22.
  · exact (show _ = 22 ∧ _ = [] from ⟨rfl, rfl⟩)
  -- `init_yregs` 172 of `y0`.
  · exact (show ∀ r ∈ (vec [BeamArg.YReg 0#u32]).val, (Frontend.yRegister r).isSome from by decide)
  -- the two `test_heap` 16 with an allocation list.
  · exact (show (Frontend.heapNeed (.AllocList (vec [(0#u32, 2#u32), (1#u32, 0#u32), (2#u32, 1#u32)]))).isSome from rfl)
  · exact (show (Frontend.heapNeed (.AllocList (vec [(0#u32, 4#u32), (1#u32, 1#u32), (2#u32, 0#u32)]))).isSome from rfl)

/-- `PutRecordLoaderShape` holds for `w`, vacuously: `w` has no `put_record` 189. -/
theorem putRecordWitness (literals : List (Option FullVal)) :
    PutRecordLoaderShape wLink wModule literals := by
  intro ctx _ index ins hins hop
  have hmem : ins ∈ wCode := List.mem_of_getElem? hins
  simp only [wCode, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    exact absurd hop (by decide)

end BeamcProofs.Top.Loader.Witness

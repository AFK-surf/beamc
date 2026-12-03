import BeamcProofs.Opt.Extracted.DualAbiFloatGuard
import BeamcProofs.Opt.Extracted.DualAbiResults

namespace BeamcProofs.Opt.Extracted.DualAbi

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok vidx_ok)
open Specret (Blocks Instructions Values)
open MergeBlocks (clone_block clone_vals)

def slowBlock (term : ssa.SsaTerm) : ssa.SsaBlock :=
  ⟨1#u32, alloc.vec.Vec.new ssa.ValId, alloc.vec.Vec.new ssa.SsaInstr, term⟩

def slowTail (generic : Option Usize) (params : Values) : ssa.SsaTerm :=
  match generic with
  | none => .Unreachable
  | some id => .TailCallDirect (UScalar.cast .U32 id) params

/-- Block 1 is inserted immediately after the first float guard. With no
float guard it follows the fast block, which is then also the entry. -/
def wrapperRows (guards : List ssa.SsaBlock) (fast slow : ssa.SsaBlock) : List ssa.SsaBlock :=
  match guards with
  | [] => [fast, slow]
  | head :: rest => head :: slow :: (rest ++ [fast])

theorem wrapper_slow_slot (guards : List ssa.SsaBlock) (fast slow : ssa.SsaBlock) :
    (wrapperRows guards fast slow)[1]? = some slow := by
  cases guards <;> rfl

private def putSlow (slow : ssa.SsaBlock) : List ssa.SsaBlock → List ssa.SsaBlock
  | [] => []
  | head :: rest => head :: slow :: rest

private theorem putSlow_snoc (slow x : ssa.SsaBlock) (front : List ssa.SsaBlock) :
    putSlow slow (front ++ [x]) = putSlow slow front ++ (if front.isEmpty then [x, slow] else [x]) := by
  cases front <;> rfl

private theorem collect_guards {guards front result : Blocks} {slow : ssa.SsaTerm}
    (run : opt.dualabi.specialize_loop10 guards (alloc.vec.Vec.new ssa.ValId)
      (alloc.vec.Vec.new ssa.SsaInstr) slow front 0#usize = ok result) :
    result.val = front.val ++ putSlow (slowBlock slow) guards.val := by
  unfold opt.dualabi.specialize_loop10 at run
  refine loop_partial _ (fun (rows, i) => i.val ≤ guards.val.length ∧
      rows.val = front.val ++ putSlow (slowBlock slow) (guards.val.take i.val))
    (fun rows => rows.val = front.val ++ putSlow (slowBlock slow) guards.val)
    ?_ _ ⟨Nat.zero_le _, by simp [putSlow]⟩ _ run
  rintro ⟨rows, i⟩ ⟨within, prior⟩
  constructor
  · intro result stop
    simp only [opt.dualabi.specialize_loop10.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i beyond
      cases Result.ok_injective stop
      have all : guards.val.length ≤ i.val := by simpa using beyond
      simpa only [List.take_of_length_le all] using prior
  · rintro ⟨rows', j⟩ step
    simp only [opt.dualabi.specialize_loop10.body, clone_block, bind_ok] at step
    split at step
    · obtain ⟨row, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ read
      obtain ⟨_, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, edited, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      have moved := add1_ok _ _ inc
      refine ⟨by omega, ?_⟩
      rw [moved, List.take_succ_eq_append_getElem inside, putSlow_snoc]
      split at edited
      · rename_i zero
        subst i
        simp [putSlow] at prior ⊢
        rw [push_ok _ _ _ edited, push_ok _ _ _ pushed, prior, List.append_assoc]
        rfl
      · rename_i nonzero
        cases Result.ok_injective edited
        have positive : i.val ≠ 0 := by
          intro zero
          apply nonzero
          scalar_tac
        have nonempty : (guards.val.take i.val).isEmpty = false := by
          rw [List.isEmpty_eq_false_iff]
          intro empty
          have length := congrArg List.length empty
          simp only [List.length_take, List.length_nil] at length
          omega
        rw [push_ok _ _ _ pushed, prior, nonempty, List.append_assoc]
        rfl
    · cases Result.ok_injective step

theorem append_fast_block {guards front result : Blocks} {fast : ssa.SsaBlock} {slow : ssa.SsaTerm}
    (empty : front.val = []) (nonempty : guards.val ≠ [])
    {middle : Blocks}
    (placed : opt.dualabi.specialize_loop10 guards (alloc.vec.Vec.new ssa.ValId)
      (alloc.vec.Vec.new ssa.SsaInstr) slow front 0#usize = ok middle)
    (pushed : alloc.vec.Vec.push middle fast = ok result) :
    result.val = wrapperRows guards.val fast (slowBlock slow) := by
  rw [push_ok _ _ _ pushed, collect_guards placed, empty, List.nil_append]
  cases h : guards.val with
  | nil => exact False.elim (nonempty h)
  | cons hd tl => rfl

/-- The fast wrapper either tail-calls the worker with the unchanged return
convention, or calls it normally and reboxes its ordered results. -/
inductive FastExit (wid : Usize) (sr : Slice ssa.ValType) (originalReturns : Types)
    (args : Values) (pending : Instructions) : Instructions → ssa.SsaTerm → Prop where
  | tail : FastExit wid sr originalReturns args pending pending (.TailCallDirect (UScalar.cast .U32 wid) args)
  | rebox {worker wrapper : Values} {boxes result : Instructions} :
      BoxResults sr originalReturns sr.val.length worker.val wrapper.val boxes.val →
      result.val = pending.val ++ [.CallDirect worker (UScalar.cast .U32 wid) args none] ++ boxes.val →
      FastExit wid sr originalReturns args pending result (.Return wrapper)

end BeamcProofs.Opt.Extracted.DualAbi

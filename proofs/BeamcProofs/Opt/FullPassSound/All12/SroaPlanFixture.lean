import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.RunStates

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.SroaPlanExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open InlineAndTco
open RealOptimizeProgram (emptyProgramWitness)
open BeamcProofs.Spec FullMachine FullSsa Extracted

def vec (rows : List α) (room : rows.length ≤ Usize.max := by scalar_tac) :
    alloc.vec.Vec α := alloc.vec.Vec.from rows room

def sourceFunction : ssa.SsaFunction :=
  { inlineMainBeforeFn with
    blocks := vec [
      ⟨0#u32, vec [0#u32], vec [
          .HeapCheck 2#u32,
          .MakeTuple 1#u32 (vec [0#u32]) false,
          .Send 2#u32 0#u32 1#u32 false],
        .Return (vec [1#u32])⟩ ]
    val_types := vec [.Term, .Term, .Term] }

def input : ssa.SsaProgram := { inlineBeforeProg with functions := vec [sourceFunction] }

def plan : witness.ProgramWitness :=
  { emptyProgramWitness with
    type_hints := vec [⟨0#u32, true, vec [.I64], vec [.Term]⟩]
    sroa_returns := vec [⟨0#u32, 1#u32⟩] }

def wrapper : ssa.SsaFunction :=
  { sourceFunction with
    blocks := vec [⟨0#u32, vec [0#u32], vec [
        .CallDirect (vec [1#u32]) 1#u32 (vec [0#u32]) none,
        .HeapCheck 2#u32, .MakeTuple 2#u32 (vec [1#u32]) false], .Return (vec [2#u32])⟩]
    val_types := vec [.Term, .Term, .Term] }

/-- Sending the tuple keeps it live in the worker after the return ABI changes. -/
def worker : ssa.SsaFunction :=
  { sourceFunction with
    id := 1#u32
    conv := .UnboxedWorker
    blocks := vec [⟨0#u32, vec [0#u32], sourceFunction.blocks.val[0].instrs,
      .Return (vec [0#u32])⟩] }

def output : ssa.SsaProgram := { input with functions := vec [wrapper, worker] }

def external : Exports := fun _ _ _ => .undefined

theorem lower_before : ∃ source, CoreToFullSsa.program (funIndex := none) input external = some source :=
  ⟨_, by with_unfolding_all rfl⟩

theorem lower_after : ∃ target, CoreToFullSsa.program (funIndex := none) output external = some target :=
  ⟨_, by with_unfolding_all rfl⟩


def bitSet (words : List U64) (room : words.length ≤ Usize.max := by scalar_tac) :
    opt.util.BitSet := ⟨vec words room⟩

def unknown : alloc.vec.Vec witness.ValFact := vec [.Any]

def effects : opt.OptStats where
  facts_accepted := 0#u32
  facts_rejected := 0#u32
  inlined := 0#u32
  tco_loops := 0#u32
  sroa_sites := 0#u32
  dual_abi := 0#u32
  gvn_removed := 0#u32
  licm_hoisted := 0#u32
  unboxed := 0#u32
  sroa_phis := 0#u32
  spec_loops := 0#u32
  escape := ⟨0#u32, 0#u32, 0#u32, 0#u32⟩
  flags_cleared := 0#u32
  bs_starts_hoisted := 0#u32
  spec_returns := 0#u32
  boxes_sunk := 0#u32
  fell_back := false
  opt_verify_on := false
  opt_verify_validated := 0#u32
  opt_verify_rejected := 0#u32
  opt_verify_reject_fn := 0#u32
  opt_verify_reject_pass := 0#u8
  opt_verify_reject_code := 0#u8

def begun : opt.OptRun :=
  { p := input
    fx := ⟨vec [vec [.Any, .Any, .Any]], vec [unknown], vec [bitSet [1#u64]], bitSet [0#u64]⟩
    st := effects
    origin := vec []
    input_bad := bitSet [0#u64]
    keys := vec []
    specs := vec []
    no_spec := bitSet []
    fell_back := false
    empty := false }

def folded : opt.OptRun :=
  { begun with
    origin := vec [0#u32]
    fx := { begun.fx with vals := vec [vec [.Any, .Tuple 1#u32, .Any]] } }

def replaced : opt.OptRun :=
  { folded with
    p := output
    origin := vec [0#u32, 0#u32]
    fx := { folded.fx with
      vals := vec [vec [.Any, .Any, .Tuple 1#u32], vec [.Any, .Tuple 1#u32, .Any]]
      rets := vec [unknown, unknown]
      exec := vec [bitSet [1#u64], bitSet [1#u64]] } }

def prepared : opt.OptRun := { replaced with no_spec := bitSet [0#u64, 0#u64] }

theorem changed : input ≠ output := by
  intro same
  have size := congrArg (fun p : ssa.SsaProgram => p.functions.val.length) same
  change 1 = 2 at size
  omega

end BeamcProofs.Opt.FullPassSound.SroaPlanExample

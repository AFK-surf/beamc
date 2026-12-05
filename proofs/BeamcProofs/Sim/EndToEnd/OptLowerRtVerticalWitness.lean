import BeamcProofs.Sim.EndToEnd.OptLowerRtVertical

namespace BeamcProofs.Sim.EndToEnd.OptLowerRtVerticalWitness

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.Pipeline (replaceFunction)
open SsaToMach.CheckedBlock (Site SiteBody)
open SsaToMach.CycleReductions (HoistedBackedge)

private def vec (rows : List α) (fits : rows.length ≤ Usize.max := by scalar_tac) :
    alloc.vec.Vec α :=
  alloc.vec.Vec.from rows fits

private def selectBlock : ssa.SsaBlock :=
  ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32],
    .Branch 0#u32 1#u32 (vec []) 2#u32 (vec [])⟩

private def returnBlock (block dst : U32) (value : I64) : ssa.SsaBlock :=
  ⟨block, vec [], vec [.ConstSmall dst value], .Return (vec [dst])⟩

private def loopHeader : ssa.SsaBlock :=
  ⟨3#u32, vec [], vec [.RedsCheck 1#u32], .Jump 4#u32 (vec [])⟩

private def loopLatch : ssa.SsaBlock :=
  ⟨4#u32, vec [], vec [], .Jump 3#u32 (vec [])⟩

private def fixture : ssa.SsaFunction :=
  ⟨0#u32, 0#u32, 0#u32, 1#u16, .Boxed, vec [.Bool], vec [.Term],
    vec [selectBlock, returnBlock 1#u32 1#u32 7#i64, returnBlock 2#u32 2#u32 13#i64,
      loopHeader, loopLatch], vec [.Bool, .Term, .Term]⟩

private def coreProgram : ssa.SsaProgram :=
  ⟨vec [], vec [fixture], vec [], vec [], vec [], vec []⟩

private def external : FullMachine.Exports := fun _ _ _ => .undefined

private def fullProgram : FullSsa.Program :=
  let code : Array FullSsa.Block := #[
      .control (.checkReductions 1), .control (.condBr (.param 1) ⟨2, []⟩ ⟨4, []⟩),
      .prim ((SsaToMach.CheckedReturn.IntExpr.constSmall 7).block 2), .control (.retMany [.param 3]),
      .prim ((SsaToMach.CheckedReturn.IntExpr.constSmall 13).block 3), .control (.retMany [.param 4]),
      .control (.checkReductions 1), .control (.condBr (.constant (.bool true)) ⟨8, []⟩ ⟨8, []⟩),
      .control (.condBr (.constant (.bool true)) ⟨6, []⟩ ⟨6, []⟩)
    ]
  { blocks := fun m => ([(0, code)].lookup m).getD #[]
    atomTable := []
    funs := (CoreToFullSsa.programLink coreProgram).funs
    exports := external }

private theorem projected : CoreToFullSsa.program coreProgram external = some fullProgram := rfl

private def entry (process : Process World) : FullMachine.State World :=
  FullMachine.State.initial ⟨0, 0⟩ process [.bool true]

private theorem placed (runtime : Runtime World) (process : Process World) :
    PlacedEntry runtime coreProgram 0#usize fixture external fullProgram fullProgram
      (entry process) (entry process) 0 0 where
  optimizedProgram := projected
  loweredProgram := projected
  functionAt := List.mem_cons_self ..
  blockInFunction := by decide
  entryAt := rfl
  finite := by
    intro linked translated
    have same := Option.some.inj (projected.symm.trans translated)
    subst linked
    exact fun _ trace => trace

private def body (runtime : Runtime World) (process : Process World) : SiteBody fullProgram runtime (entry process) where
  cost := 1#u32
  positive := by decide
  condition := .param 1
  yes := 2
  no := 4
  yesForward := by change 1 < 2; decide
  noForward := by change 1 < 4; decide
  branch := rfl
  yesReturn :=
    { expr := .constSmall 7, slot := 2, fits := by decide, body := rfl, terminal := .inr rfl, outermost := rfl }
  noReturn :=
    { expr := .constSmall 13, slot := 3, fits := by decide, body := rfl, terminal := .inr rfl, outermost := rfl }

private theorem hoisted : Nonempty (HoistedBackedge fixture 1#u32) := by
  let input := { loopHeader with instrs := vec [] }
  obtain ⟨out, placed, contents⟩ := SsaToMach.LowerRtPlacement.hoist_reds_rows input 1#u32
    (by change 0 < Usize.max; scalar_tac)
  have same : out = loopHeader.instrs := by
    apply alloc.vec.Vec.ext
    rw [contents]
    rfl
  rw [same] at placed
  exact ⟨⟨3#u32, 4#u32, by decide, by decide, by decide, input, placed, rfl, rfl, rfl, rfl⟩⟩

/-- The linked function contains a concrete conditional return and a
two-block hoisted backedge. -/
theorem site_and_backedge (runtime : Runtime World) (process : Process World) :
    Nonempty (Site fullProgram runtime (entry process)) ∧ Nonempty (HoistedBackedge fixture 1#u32) :=
  ⟨⟨(placed runtime process).site (by decide) (body runtime process) rfl⟩, hoisted⟩

end BeamcProofs.Sim.EndToEnd.OptLowerRtVerticalWitness

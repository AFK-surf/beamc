import BeamcProofs.Opt.FullPassSound.Stuttering
import BeamcProofs.Opt.FullPassSound.SinkBoxes
import BeamcProofs.Opt.FullPassSound.SpecLoopDeopt
import BeamcProofs.Opt.FullPassSound.TcoStuttering
import BeamcProofs.Opt.FullPassSound.InlineStuttering
import BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge
import BeamcProofs.Opt.FullPassSound.ExtractedPassFullTrace
import BeamcProofs.Opt.FullPassSound.ExtractedPassFullTraceComplete
import BeamcProofs.Opt.FullPassSound.ExtractedCorePassesFullTrace
import BeamcProofs.Opt.FullPassSound.ExtractedCleanupPassesFullTrace
import BeamcProofs.Opt.FullPassSound.ExtractedEscapeFullTrace
import BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTrace
import BeamcProofs.Opt.FullPassSound.RealOptimizeProgramFullTraceWitness
import BeamcProofs.Opt.FullPassSound.NonEmptyPassClosedLoopWitness
import BeamcProofs.Opt.FullPassSound.NonReflexiveMergeBlocksWitness
import BeamcProofs.Opt.FullPassSound.FullTracePipeline

/-! # Pure-Symbolic `FullTraceRefines` Top-Level Aggregator

Provides a lightweight, **zero-`cbv`**, **zero-`*Cbv`-dependency** top-level
entry point for all Phase 3 symbolic `StutteringSimulation` and real extracted
`FullTraceRefines` / `ProductionOptStage.of*FullTrace` modules.

Future Phase 3 waves can import `BeamcProofs.Opt.FullPassSound.SymbolicFullTrace`
directly and build in seconds without ever pulling in the legacy `All12/*Cbv`
concrete evaluation modules.
-/

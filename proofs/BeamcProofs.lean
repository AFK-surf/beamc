/-
Root of the `beamc-core` correctness proofs (Phase 2) and the default target
(`lake build BeamcProofs`): the import closure of the top-level theorem `BeamcProofs.Top`.
Every other module is imported by the generated root `BeamcProofsExtra.lean`
(`scripts/split-roots.py`) and built by `lake build BeamcProofsExtra`. `scripts/audit.sh`
checks that every proof module is reachable from one of the two roots.
-/
import BeamcProofs.Top

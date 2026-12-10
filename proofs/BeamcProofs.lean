/-
Root of the `beamc-core` correctness proofs (Phase 2) and the default target
(`lake build BeamcProofs`): the import closure of the top-level theorem `BeamcProofs.Top`.
`lake build BeamcProofsExtra` builds every proof module (`globs = ["BeamcProofs.+"]`), so
the modules outside the closure are built and audited without any generated list.
-/
import BeamcProofs.Top

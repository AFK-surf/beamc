/- Forward simulations for reference CoreSSA optimization passes. -/
import BeamcProofs.Opt.PassSound.Fold
import BeamcProofs.Opt.PassSound.Unbox
import BeamcProofs.Opt.PassSound.Fixnum
import BeamcProofs.Opt.PassSound.Dce
import BeamcProofs.Opt.PassSound.DceNothrow
import BeamcProofs.Opt.PassSound.Tco
import BeamcProofs.Opt.Extracted.TcoLayout
import BeamcProofs.Opt.Extracted.Fold
import BeamcProofs.Opt.Extracted.Dce
import BeamcProofs.Opt.InlineTrace
import BeamcProofs.Opt.PassSound.Inline
import BeamcProofs.Opt.PassSound.Gvn
import BeamcProofs.Opt.PassSound.Licm
import BeamcProofs.Opt.PassSound.Sink
import BeamcProofs.Opt.PassSound.Sroa
import BeamcProofs.Opt.PassSound.DualAbi
import BeamcProofs.Opt.PassSound.Spec

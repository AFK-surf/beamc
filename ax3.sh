. ~/beamc-cache/tools/env.sh
C=$(ls -td ~/beamc-cache/hot/*/proofs | grep -v '\.tmp/' | head -1)
cd proofs; cp lake-manifest.json ../orig-manifest.json; cp "$C/remote-manifest.json" lake-manifest.json
D=$(mktemp -d); F=$D/Ax.lean
printf 'import BeamcProofs.RouteB.Checker.WordRules\nimport BeamcProofs.RouteB.Checker.TypeSet\nopen BeamcProofs.RouteB.Cut.Word\n#print axioms rule_sound_W_I64_CMP\n#print axioms rule_sound_W_UNBOX\n#print axioms rule_sound_W_I64_ARITH\n#print axioms rule_sound_W_TERM_ORDER\n#print axioms rule_sound_W_TERM_ADD\n#print axioms rule_sound_W_TYPE_SET\n#print axioms typeSetRun_of\n#print axioms BeamcProofs.Sim.ReprRules.TypeShape.typeShape_sound\n#print axioms word_rule_sound_of\n#print axioms BeamcProofs.RouteB.Cut.Wexpand.wexpand_sound\n#print axioms BeamcProofs.RouteB.Cut.Wexpand.wexpandSoundThm_of\n#print axioms BeamcProofs.RouteB.Cut.Wexpand.wexpandFrameThm\n' > $F
bash ~/beamc-cache/bin/beamc-gate.sh light --who B3 --what "rule9 axioms" -- bash -c "lake build BeamcProofs.RouteB.Checker.WordRules BeamcProofs.RouteB.Checker.TypeSet 2>&1 | grep -v '^trace\|^✔\|^⣿' | grep -B2 -A10 error | head -40; lake env lean $F"; rc=$?
cp ../orig-manifest.json lake-manifest.json; rm -rf $D; exit $rc

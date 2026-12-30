"""Regression test for missing definitions in Aeneas external templates."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from project_common import check_external_models


class ExternalModels(unittest.TestCase):
    def test_single_line_and_wrapped_axioms_need_definitions(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            template = root / "FunsExternal_Template.lean"
            template.write_text("axiom Fixture.branch : Bool\naxiom\n  Fixture.from_residual : Bool\n")
            model = root / "FunsExternal.lean"
            model.write_text("opaque Fixture.from_residual : Bool := true\n")

            with self.assertRaises(SystemExit) as missing:
                check_external_models(root, [template])
            self.assertEqual(str(missing.exception).splitlines(), [
                f"extract.sh: proofs/BeamcCore/{root.name}/FunsExternal.lean does not define Fixture.branch",
                f"extract.sh: proofs/BeamcCore/{root.name}/FunsExternal.lean does not define Fixture.from_residual",
            ])

            model.write_text("def Fixture.branch : Bool := true\ndef Fixture.from_residual : Bool := false\n")
            check_external_models(root, [template])


if __name__ == "__main__":
    unittest.main()

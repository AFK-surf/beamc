import BeamcProofs.Top.DirectBif

/-!
# Direct-BIF keys as beamrt reads them (INST-BIFKEY)

Hand-written beside the generated registry `Top/DirectBif.lean` (`gen-direct-bif.py`).
-/

namespace BeamcProofs.Top

/-- **The direct-BIF keys as beamrt reads them**, against an atom table (INST-BIFKEY): the key's
low `MODULE_BITS` are the atom of the called BIF's module (not the caller's), the rest the
registry id, whose function name beamrt resolves by name (the table's first atom of that name). -/
def directBifKeyOf (atoms : List String) (key : Nat) : Option (Nat × Nat × Nat) :=
  match directBifMfas[key / 2 ^ directBifModuleBits]? with
  | some (_, f, a) => (atoms.idxOf? f).map fun fa => (key % 2 ^ directBifModuleBits, fa, a)
  | none => none

end BeamcProofs.Top

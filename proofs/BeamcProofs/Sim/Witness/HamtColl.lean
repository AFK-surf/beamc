/-
**The HAMT collision witness** (E4b): the representation `FullRepr.hamt` instantiated on a real
HAMT map with a collision node, the words `beamrt::map::from_pairs` builds for the 40 keys of
`Witness/Hamt.lean` plus two small integers whose `key_hash` agree in the low 60 bits
(`Witness/HamtCollDump.lean`, regenerated and compared byte for byte by the beamrt unit test
`map::tests::hamt_coll_witness_matches_proofs`). The check is one `decide` of `HamtCheck.root`,
whose soundness (`HamtCheck.root_sound`) turns it into the representation.

Like `Witness/Hamt.lean` it covers the layout only: the hash is the dumped `key_hash` of each
key; its agreement with `hash_term` is the open row HAMT-HASH-SSOT.
-/
import BeamcProofs.Sim.FullReprHamtCheck
import BeamcProofs.Sim.Witness.HamtCollDump

namespace BeamcProofs.Sim.Witness.HamtColl

open BeamcProofs.Spec BeamcProofs.Sim HamtCollDump

/-- The dumped words. -/
def mem : Mem := fun a => words.lookup a

/-- The dumped `key_hash` of the keys. -/
def hash : FullVal → UInt64
  | .int n => (hashes.lookup n).getD 0
  | _ => 0

def view : HeapView where
  stable := mem
  bins _ := none
  keyHash := hash

def check : Option (List (FullVal × FullVal)) := HamtCheck.root mem hash pairs 200 root

theorem check_isSome : check.isSome = true := by decide

/-- **The witness.** The root word represents the map of the 42 bindings. -/
theorem witness : FullRepr view (BitVec.ofNat 64 (root + 2)) (.map (check.get check_isSome)) :=
  HamtCheck.root_sound (h := view) (Option.some_get check_isSome).symm

/-- All 42 bindings are there. -/
theorem witness_size : (check.get check_isSome).length = 42 := by decide

/-- The two colliding keys hash to the same low 60 bits (all 12 levels' slots) but not the same
64 bits. -/
theorem witness_keys_collide :
    hash (.int 458007929729350301) % 2 ^ 60 = hash (.int (-210003321956238837)) % 2 ^ 60 ∧
      hash (.int 458007929729350301) ≠ hash (.int (-210003321956238837)) := by
  decide

/-- The trie holds a collision node: a stored meta word of kind 3 holding 2 pairs. -/
theorem witness_has_collision : words.any (fun aw => aw.2 == mapMeta 2 3) = true := by decide

end BeamcProofs.Sim.Witness.HamtColl

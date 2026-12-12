/-
**The HAMT witness** (E4b, R10): the representation `FullRepr.hamt` instantiated on a real HAMT
map, the words `beamrt::map::from_pairs` builds for 40 small-integer keys
(`Witness/HamtDump.lean`, regenerated and compared byte for byte by the beamrt unit test
`map::tests::hamt_witness_matches_proofs`). The check is one `decide` of `HamtCheck.root`, whose
soundness (`HamtCheck.root_sound`) turns it into the representation.

It covers the layout only: the hash is the dumped `key_hash` of each key, a table, not a model of
`hash_term`; their agreement is the open row HAMT-HASH-SSOT.
-/
import BeamcProofs.Sim.FullReprHamtCheck
import BeamcProofs.Sim.Witness.HamtDump

namespace BeamcProofs.Sim.Witness.Hamt

open BeamcProofs.Spec BeamcProofs.Sim HamtDump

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

/-- **The witness.** The root word represents the map of the 40 bindings. -/
theorem witness : FullRepr view (BitVec.ofNat 64 (root + 2)) (.map (check.get check_isSome)) :=
  HamtCheck.root_sound (h := view) (Option.some_get check_isSome).symm

/-- All 40 bindings are there. -/
theorem witness_size : (check.get check_isSome).length = 40 := by decide

/-- The trie has two levels: the root has an inner-node child (a boxed child word). -/
theorem witness_two_levels :
    (List.range 32).any (fun i => (mem (root + 24 + 8 * i)).any fun w => w.toNat % 8 == 2) = true := by
  decide

end BeamcProofs.Sim.Witness.Hamt
